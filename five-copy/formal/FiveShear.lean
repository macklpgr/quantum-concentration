import FivePower

/-! The orthogonal shear on the five tensor factors. -/
noncomputable section
namespace Five
open Finset
variable {n : ℕ}

section
variable {X : Type} [AddCommGroup X] [Module K X]

def tilt (a : K) (x : K → X) (i : K) :=
  x i + a • (i • (∑ j, x j) - ∑ j, j • x j)

lemma k0 : (∑ _ : K, (1:K)) = 0 := by rw [five_sum]; decide
lemma k1 : (∑ j : K, j) = 0 := by rw [five_sum]; decide
lemma k2 : (∑ j : K, j*j) = 0 := by rw [five_sum]; decide

lemma sum_tilt (a : K) (x : K → X) :
    (∑ i, tilt a x i) = ∑ i, x i := by
  simp only [tilt, sum_add_distrib, ← Finset.smul_sum, sum_sub_distrib, ← sum_smul, k1,
    zero_smul]
  have h (y : X) : (∑ _ : K, y) = 0 := by
    simpa only [sum_smul, one_smul, zero_smul] using congrArg (· • y) k0
  rw [h,sub_zero,smul_zero,add_zero]

lemma moment_tilt (a : K) (x : K → X) :
    (∑ i, i • tilt a x i) = ∑ i, i • x i := by
  simp only [tilt, smul_add, smul_comm _ a, sum_add_distrib, ← Finset.smul_sum]
  simp only [smul_sub, ← mul_smul, sum_sub_distrib, ← sum_smul, k1, k2, zero_smul, sub_zero,
    smul_zero, add_zero]

lemma tilt_inverse (a : K) (x : K → X) : tilt (-a) (tilt a x) = x := by
  funext i
  rw [tilt, sum_tilt, moment_tilt, tilt, neg_smul, add_neg_cancel_right]

def tiltEquiv (a : K) : (K → X) ≃ (K → X) where
  toFun := tilt a
  invFun := tilt (-a)
  left_inv := tilt_inverse a
  right_inv x := by simpa only [neg_neg] using tilt_inverse (-a) x

lemma tilt_sub (a : K) (x y : K → X) (i : K) :
    tilt a (fun j => x j - y j) i = tilt a x i - tilt a y i := by
  simp only [tilt, sum_sub_distrib, smul_sub]
  abel
end

lemma pair_sum (x : K → V n) (y : V n) :
    pair (∑ i, x i) y = ∑ i, pair (x i) y := by
  simp only [pair, Finset.sum_apply, Finset.sum_mul]
  rw [sum_comm]

lemma pair_sum' (x : V n) (y : K → V n) :
    pair x (∑ i, y i) = ∑ i, pair x (y i) := by
  rw [pair_swap, pair_sum]
  simp_rw [pair_swap _ x]

lemma tilt_adjoint (a : K) (x y : K → V n) :
    (∑ i, pair (tilt a x i) (y i)) = ∑ i, pair (x i) (tilt (-a) y i) := by
  simp only [tilt, pair_add, pair_add', pair_smul, pair_smul', pair_sub, pair_sub',
    neg_mul, sum_add_distrib, sum_neg_distrib, ← Finset.mul_sum, sum_sub_distrib]
  simp_rw [← pair_smul' _ (∑ j, x j), ← pair_smul _ _ (∑ j, y j)]
  simp only [← pair_sum', ← pair_sum]
  ring

lemma tilt_dot (a : K) (x y : K → V n) :
    (∑ i, pair (tilt a x i) (tilt a y i)) = ∑ i, pair (x i) (y i) := by
  rw [tilt_adjoint, tilt_inverse]

#print axioms tilt_dot
end Five
