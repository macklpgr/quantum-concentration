import FiveIsotropic

/-! Stabilizer fidelity from maximal commuting Weyl systems. Averages run over
all phase-space labels, so there is no choice of a character basis. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

def stabilizer (g : State n) : Prop :=
  g ≠ 0 ∧ ∃ L : Finset (Point n), full L ∧
    ∀ u ∈ L, ∃ j : K, weyl u g = phase j • g

def overlaps (ψ : State n) : Set ℝ :=
  insert 0 {x | ∃ g : State n, stabilizer g ∧ x = ‖ov ψ g‖ ^ 2 / energy g}

def fidelity (ψ : State n) : ℝ := sSup (overlaps ψ)

lemma energy_nonneg (g : State n) : 0 ≤ energy g :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma energy_pos {g : State n} (h : g ≠ 0) : 0 < energy g := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  change g x ≠ 0 at hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x,mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)⟩

lemma overlap_bound (ψ : State n) (hn : normalized ψ) {x : ℝ} (hx : x ∈ overlaps ψ) :
    x ≤ 1 := by
  rcases hx with hx|⟨g,hg,rfl⟩
  · exact hx.le.trans zero_le_one
  rw [div_le_iff₀ (energy_pos hg.1), one_mul]
  have hr := energy_nonneg (residual ψ g)
  rw [residual_energy ψ g hn] at hr
  exact sub_nonneg.mp hr

theorem fidelity_le (ψ : State n) (hn : normalized ψ) : fidelity ψ ≤ 1 :=
  csSup_le ⟨0, Set.mem_insert _ _⟩ (fun _ h => overlap_bound ψ hn h)

theorem fidelity_bound (ψ : State n) (hn : normalized ψ) (g : State n) (hg : stabilizer g) :
    ‖ov ψ g‖^2 ≤ fidelity ψ * energy g := by
  apply (div_le_iff₀ (energy_pos hg.1)).mp
  exact le_csSup ⟨1, fun _ h => overlap_bound ψ hn h⟩ (Or.inr ⟨g,hg,rfl⟩)

def translate (L : Finset (Point n)) (r : Point n) (ψ : State n) : State n :=
  fun x => ∑ u ∈ L, phase (bracket r u) * weyl u ψ x

theorem translate_eigen {L : Finset (Point n)} (h : full L) (r : Point n)
    (ψ : State n) {a : Point n} (ha : a ∈ L) :
    weyl a (translate L r ψ) = phase (-bracket r a) • translate L r ψ := by
  funext x
  change phase _ * (∑ u ∈ L, phase (bracket r u) * weyl u ψ (x-a.1)) =
    phase (-bracket r a) * ∑ u ∈ L, phase (bracket r u) * weyl u ψ x
  conv_rhs => rw [← h.sum_shift ha (fun u => phase (bracket r u) * weyl u ψ x)]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [mul_left_comm]
  change phase (bracket r u) * weyl a (weyl u ψ) x = _
  rw [weyl_add,h.iso a ha u hu,mul_zero, phase.map_zero_eq_one,one_mul,
    ← mul_assoc, ← AddChar.map_add_eq_mul,bracket_add,neg_add_cancel_left]

theorem bracket_parseval (L : Finset (Point n)) (g : Point n → ℂ) :
    (∑ r, ‖∑ u ∈ L, phase (bracket r u)*g u‖^2) =
      ((5:ℝ)^n)^2 * ∑ u ∈ L, ‖g u‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,
    normmul, map_sum, map_mul,phase_conj, Finset.sum_mul_sum]
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  have he (v : Point n) : (∑ r, phase (bracket r u) * g u *
      (phase (-bracket r v)*conj (g v))) =
      (if u=v then ((5:ℂ)^n)^2 else 0) * (g u * conj (g v)) := by
    rw [← delta, Finset.sum_mul]
    apply sum_congr rfl
    intro r _
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [he, ite_mul, zero_mul]
  simp [hu]

lemma translate_ov (L : Finset (Point n)) (r : Point n) (ψ : State n) :
    ov ψ (translate L r ψ) = ∑ u ∈ L, phase (bracket r u)*coeff ψ u := by
  simp only [ov, translate, coeff, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro x _
  ring

lemma translate_energy {L : Finset (Point n)} (h : full L)
    (ψ : State n) (hn : normalized ψ) :
    (∑ r, energy (translate L r ψ)) = ((5:ℝ)^n)^2 * 5^n := by
  change (∑ r, ∑ x, ‖∑ u ∈ L, phase (bracket r u)*weyl u ψ x‖^2) = _
  rw [sum_comm]
  simp_rw [fun x => bracket_parseval L (fun u => weyl u ψ x)]
  rw [← Finset.mul_sum, sum_comm]
  change ((5:ℝ)^n)^2 * (∑ u ∈ L, energy (weyl u ψ)) = _
  simp only [weyl_energy, show energy ψ = 1 from hn, sum_const, nsmul_eq_mul, h.size, mul_one]

theorem commuting_bound {L : Finset (Point n)} (h : full L)
    (ψ : State n) (hn : normalized ψ) :
    (∑ u ∈ L, ‖expect ψ u‖ ^ 2) ≤ fidelity ψ * 5^n := by
  have hm : (∑ r, ‖ov ψ (translate L r ψ)‖^2) ≤
      ∑ r, fidelity ψ * energy (translate L r ψ) := by
    apply sum_le_sum
    intro r _
    by_cases hg : translate L r ψ = 0
    · simp [hg,ov,energy]
    · exact fidelity_bound ψ hn _ ⟨hg,L,h,fun a ha => ⟨_, translate_eigen h r ψ ha⟩⟩
  simp_rw [translate_ov, bracket_parseval,coeff_norm] at hm
  rw [← Finset.mul_sum,translate_energy h ψ hn,mul_left_comm (fidelity ψ)] at hm
  exact le_of_mul_le_mul_left hm (by positivity)

#print axioms translate_eigen
#print axioms bracket_parseval
#print axioms commuting_bound
end Five
