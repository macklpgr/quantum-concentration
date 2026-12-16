import FivePairing

/-! Summing the pointwise bound. Cauchy--Schwarz costs at most the
three-excitation mass, leaving a nonnegative fourth- and fifth-order remainder. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {X : Type} [Fintype X] [DecidableEq X]

lemma inMass_nonneg (f : X → ℂ) (L : Finset X) : 0 ≤ inMass L f :=
  sum_nonneg (fun _ _ => by split <;> positivity)
lemma outMass_nonneg (f : X → ℂ) (L : Finset X) : 0 ≤ outMass L f :=
  sum_nonneg (fun _ _ => by split <;> positivity)

lemma transfer_sum (f : X → ℂ) (L : Finset X) (e : (K → X) ≃ (K → X)) :
    (∑ v, transfer f L v (e v)) ≤ 5 * inMass L f ^2 * outMass L f ^3 := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (restricted f (lone L))
      (fun v => restricted f (far L) (e v))
  have he := Equiv.sum_comp e (fun w => restricted f (far L) w ^2)
  rw [he, lone_total, far_total] at hc
  have ha := inMass_nonneg f L
  have hb := outMass_nonneg f L
  unfold transfer
  apply le_of_sq_le_sq _ (by positivity)
  exact hc.trans (by nlinarith only [show 0 ≤ inMass L f ^4 * outMass L f ^6 by positivity])

lemma reverse_sum (f : X → ℂ) (L : Finset X) (e : (K → X) ≃ (K → X)) :
    (∑ v, transfer f L (e v) v) ≤ 5 * inMass L f ^2 * outMass L f ^3 := by
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]
  exact transfer_sum f L e.symm

lemma credit_sum (f : X → ℂ) (L : Finset X) :
    (∑ v, credit f L v) =
      2 * inMass L f ^5 + 5 * inMass L f ^4 * outMass L f - (inMass L f + outMass L f)^5 := by
  unfold credit
  rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,vacuum_total,lone_total,tensor_total,
    in_out]

lemma sector_estimate (f : X → ℂ) (L : Finset X) (e : (K → X) ≃ (K → X))
    (h : ∀ v, credit f L v + credit f L (e v) - 2 * transfer f L v (e v) -
        2 * transfer f L (e v) v ≤ 2 * (tensor f v * conj (tensor f (e v))).re) :
    (5 * inMass L f - 4 * (inMass L f + outMass L f)) * (inMass L f + outMass L f)^4 ≤
      (∑ v, tensor f v * conj (tensor f (e v))).re := by
  have hs := sum_le_sum (s:=univ) (fun v _ => h v)
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum, Equiv.sum_comp e (credit f L),credit_sum] at hs
  rw [Complex.re_sum]
  have ha := inMass_nonneg f L
  have hb := outMass_nonneg f L
  linarith only [hs,transfer_sum f L e,reverse_sum f L e,
    show 0 ≤ 10 * inMass L f * outMass L f ^4 + 3 * outMass L f ^5 by positivity]

#print axioms sector_estimate
end Five
