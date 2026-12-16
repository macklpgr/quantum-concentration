import FiveSharp

/-! The mass of a single nonzero score of the dimension-five decoder.
This is the distinction between a prescribed outcome and pooling them. -/
noncomputable section
namespace Five
open Finset
variable {n : ℕ}

def scoreMass (ψ : State n) (h : K) : ℝ :=
  ∑ o, if bracket (first o) (second o) = h then mass ψ o else 0

lemma score_invert (ψ : State n) (h : K) :
    (∑ k, scoreMoment ψ k * phase (k*(-h))) = (5:ℂ) * ↑(scoreMass ψ h) := by
  unfold scoreMoment law scoreMass
  simp only [Finset.sum_mul,Complex.ofReal_sum]
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl (fun o _ => ?_)
  simp only [mul_assoc,← AddChar.map_add_eq_mul,← mul_add,← Finset.mul_sum,sum_phase,
    ← sub_eq_add_neg,sub_eq_zero]
  split_ifs <;> simp [mul_comm]

theorem nonzero_mass (ψ : State n) (hn : normalized ψ) (h : K) (hh : h ≠ 0) :
    scoreMass ψ h = success ψ / 4 := by
  have h0 : scoreMoment ψ 0 = 1 := by
    simpa only [scoreMoment, law, zero_mul, AddChar.map_zero_eq_one,mul_one] using law_one ψ hn
  have hei (k : K) : scoreMoment ψ k * phase (k*(-h)) =
      (if k=0 then 1-scoreMoment ψ 1 else 0) + scoreMoment ψ 1 * phase (k*(-h)) := by
    by_cases hk : k=0
    · simp [hk,h0]
    rw [score_const ψ k hk,if_neg hk,zero_add]
  have ht := score_invert ψ h
  simp_rw [hei] at ht
  rw [sum_add_distrib,Fintype.sum_ite_eq',← Finset.mul_sum,sum_phase,
    if_neg (neg_ne_zero.mpr hh),mul_zero,add_zero] at ht
  have hr := congrArg Complex.re ht
  norm_num at hr
  linarith only [hr,exact_moment ψ hn]

lemma prescribed_phase (κ h : K) :
    (6*κ*3+h=0 ↔ h = -3*κ) ∧ (h = -3*κ ↔ -2*h=κ) := by
  revert κ h
  decide

theorem prescribed_mass (ψ : State n) (hn : normalized ψ) (κ : K) (hk : κ ≠ 0) :
    scoreMass ψ (-3*κ) = success ψ / 4 :=
  nonzero_mass ψ hn _ (mul_ne_zero (by decide) hk)

def thirdMatrix (i j : K) : K := ∑ m : K, ∑ l : K, (i-m)^3 * (m-l)^3 * (l-j)^3

lemma third_entry (i j : K) : thirdMatrix i j = i-j := by
  have e : ∀ i j : K, thirdMatrix i j = i-j := by
    simp only [thirdMatrix,five_sum]
    decide
  exact e i j

theorem third_tilt (x : K → V n) (a i : K) :
    x i + a • (∑ j, thirdMatrix i j • x j) = tilt a x i := by
  simp only [third_entry, sub_smul, sum_sub_distrib, ← Finset.smul_sum, tilt]

#print axioms third_tilt
#print axioms nonzero_mass
#print axioms prescribed_phase
#print axioms prescribed_mass
end Five
