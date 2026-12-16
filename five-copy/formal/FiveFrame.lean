import FiveFixed

/-! A Weyl orbit is a tight frame. Stabilizer rays need not be normalized. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

def analysis5 (g ψ : State n) (v : Point n) : ℂ := ov (weyl v g) ψ

def frameSize (g : State n) : ℝ := 5^n * energy g

lemma frame_delta (g : State n) (x y : V n) :
    (∑ v, conj (weyl v g x) * weyl v g y) = if x = y then (frameSize g : ℂ) else 0 := by
  have hb (p q : V n) :
      conj (weyl (p,q) g x) * weyl (p,q) g y =
        phase (pair q (y-x)) * (g (y-p) * conj (g (x-p))) := by
    simp only [weyl,map_mul,phase_conj,pair_sub']
    rw [show pair q y - pair q x =
      -(pair q x - 3*pair q p) + (pair q y - 3*pair q p) by ring,
      AddChar.map_add_eq_mul]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [hb, ← Finset.sum_mul, sum_pair, sub_eq_zero]
  by_cases h : x=y
  · subst y
    simp only [↓reduceIte, ← normmul, ← Finset.mul_sum]
    have ht : (∑ i, (↑(‖g (x - i)‖ ^ 2) : ℂ)) = ∑ i, (↑(‖g i‖^2) : ℂ) :=
      Equiv.sum_comp (Equiv.subLeft x) (fun p => (↑(‖g p‖^2) : ℂ))
    rw [ht]
    simp only [frameSize, energy, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
    norm_num
  simp [Ne.symm h,h]

lemma frame_inner {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (b : Y → X → ℂ) (c : ℂ)
    (hb : ∀ x y, (∑ v, conj (b v x) * b v y) = if x = y then c else 0)
    (f h : X → ℂ) :
    (∑ v, (∑ x, conj (b v x) * f x) * conj (∑ y, conj (b v y) * h y)) =
      c * ∑ x, f x * conj (h x) := by
  simp only [map_sum, map_mul, starRingEnd_self_apply, Fintype.sum_mul_sum]
  rw [sum_comm, Finset.mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [sum_comm]
  have he (y : X) :
      (∑ v, conj (b v x) * f x * (b v y * conj (h y))) =
      (if x = y then c else 0) * (f x * conj (h y)) := by
    rw [← hb,Finset.sum_mul]
    refine sum_congr rfl (fun v _ => ?_)
    ring
  simp_rw [he,ite_mul,zero_mul]
  rw [Fintype.sum_ite_eq]

lemma frame_total (g ψ : State n) (hn : normalized ψ) :
    (∑ v, ‖analysis5 g ψ v‖^2) = frameSize g := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,normmul,analysis5,ov]
  rw [frame_inner (fun v => weyl v g) _ (frame_delta g), show (∑ x, ψ x * conj (ψ x)) = 1 by
    simp_rw [← normmul, ← Complex.ofReal_sum, show ∑ x, ‖ψ x‖^2 = 1 from hn, Complex.ofReal_one],
    mul_one]

lemma frame_fidelity (g ψ : State n) (L : Finset (Point n)) (hL : full L)
    (he : ∀ v ∈ L, ∃ j, weyl v g = phase j • g) :
    (∑ v, if v ∈ L then ‖analysis5 g ψ v‖^2 else 0) = 5^n * ‖ov ψ g‖^2 := by
  rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter]
  calc
    _ = ∑ _v ∈ L, ‖ov ψ g‖^2 := by
      refine sum_congr rfl (fun v hv => ?_)
      obtain ⟨j,hj⟩ := he v hv
      rw [analysis5,← ov_flip,Complex.norm_conj,hj,ov_smul,norm_mul,phase_norm,one_mul]
    _ = _ := by rw [sum_const,nsmul_eq_mul,hL.size]

#print axioms frame_total
#print axioms frame_fidelity
end Five
