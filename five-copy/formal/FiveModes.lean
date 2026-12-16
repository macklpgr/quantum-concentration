import FiveWeight

/-! The five orthogonal components along one Weyl direction. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

lemma ov_sum {ι : Type} [Fintype ι] (f : State n) (g : ι → State n) :
    ov f (∑ i, g i) = ∑ i, ov f (g i) := by
  simp only [ov, Finset.sum_apply, Finset.mul_sum]
  rw [sum_comm]

lemma weyl_sum {ι : Type} [Fintype ι] (u : Point n) (g : ι → State n) :
    weyl u (∑ i, g i) = ∑ i, weyl u (g i) := by
  funext x
  simp only [weyl,Finset.sum_apply,Finset.mul_sum]

lemma weyl_scale (u : Point n) (c : ℂ) (f : State n) :
    weyl u (c • f) = c • weyl u f := by
  funext x
  simp only [weyl,Pi.smul_apply, smul_eq_mul]
  ring

def mode (ψ : State n) (v : Point n) (a : K) : State n :=
  ∑ j : K, (phase (-(a*j))/5) • weyl (j • v) ψ

lemma mode_sum (ψ : State n) (v : Point n) : ∑ a, mode ψ v a = ψ := by
  funext x
  simp only [mode,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  simp only [← Finset.sum_mul, ← Finset.sum_div, ← mul_neg, sum_phase,neg_eq_zero]
  rw [Finset.sum_eq_single (0:K)]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

lemma mode_eigen (ψ : State n) (v : Point n) (a k : K) :
    weyl (k • v) (mode ψ v a) = phase (a*k) • mode ψ v a := by
  unfold mode
  rw [weyl_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft k), Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  funext x
  rw [weyl_scale]
  simp only [Pi.smul_apply, smul_eq_mul, weyl_add,bracket_smul,bracket_smul',
    bracket_same,mul_zero,AddChar.map_zero_eq_one,one_mul,Equiv.coe_addLeft,add_smul]
  have h : phase (a*k) * phase (-(a*(k+j))) = phase (-(a*j)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [← h]
  ring

lemma orthogonal_modes (v : Point n) {x y : State n} {a b : K}
    (hx : weyl v x = phase a • x) (hy : weyl v y = phase b • y)
    (hab : a ≠ b) : ov x y = 0 := by
  by_contra hn
  apply hab
  have h : ov x y = phase (b-a) * ov x y := by
    conv_lhs => rw [← ov_weyl x y v,hx,hy]
    -- Move the phases between the two inputs.
    simp only [ov,Pi.smul_apply,smul_eq_mul,map_mul,phase_conj, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  exact (sub_eq_zero.mp (detect_phase hn h)).symm

lemma mode_eigen_one (ψ : State n) (v : Point n) (a : K) :
    weyl v (mode ψ v a) = phase a • mode ψ v a := by
  simpa only [one_smul,mul_one] using mode_eigen ψ v a 1

def massMode (ψ : State n) (v : Point n) (a : K) := energy (mode ψ v a)

lemma mode_overlap (ψ : State n) (v : Point n) (a : K) :
    ov ψ (mode ψ v a) = (massMode ψ v a : ℂ) := by
  conv_lhs => arg 1; rw [← mode_sum ψ v]
  rw [← ov_flip,ov_sum,Finset.sum_eq_single a]
  · simp [massMode]
  · intro i _ hi
    exact orthogonal_modes v (mode_eigen_one _ _ _) (mode_eigen_one _ _ _) (Ne.symm hi)
  · simp

lemma mode_spectrum (ψ : State n) (v : Point n) (k : K) :
    coeff ψ (k • v) = ∑ a, phase (k*a) * (massMode ψ v a : ℂ) := by
  unfold coeff
  conv_lhs => arg 2;arg 2; rw [← mode_sum ψ v]
  rw [weyl_sum,ov_sum]
  apply sum_congr rfl
  intro a _
  rw [mode_eigen, ov_smul, mode_overlap,mul_comm a k]

lemma mode_total (ψ : State n) (hn : normalized ψ) (v : Point n) :
    ∑ a, massMode ψ v a = 1 := by
  have h := mode_spectrum ψ v 0
  simp only [zero_smul, coeff, weyl_zero,ov_self,show energy ψ=1 from hn,
    zero_mul,AddChar.map_zero_eq_one,one_mul,← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h.symm

lemma mode_collision (ψ : State n) (hn : normalized ψ) (v : Point n) :
    5 * ∑ a, (massMode ψ v a)^2 = 1 + 4 * pairMean ψ v := by
  have h := parseval5 (fun a => (massMode ψ v a : ℂ))
  simp only [← mode_spectrum,coeff_norm,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    moment_powers ψ hn] at h
  exact h.symm

#print axioms mode_spectrum
#print axioms mode_collision
end Five
