import FiveProduct

/-! The cyclic AM–GM bound. The split 2 + 3 is chosen so that no fractional
moments remain in the estimate for the decoder. -/
noncomputable section
namespace Five
open Finset
variable {n : ℕ}

theorem cycle_mean (x : K → ℝ) (hx : ∀ i, 0 ≤ x i) :
    5 * ∏ i, x i ≤ ∑ i, x i ^ 2 * x (i+1) ^ 3 := by
  have hz (i : K) (_ : i ∈ univ) : 0 ≤ x i ^ 2 * x (i+1)^3 :=
    mul_nonneg (sq_nonneg _) (pow_nonneg (hx _) _)
  have hw : (∑ _ : K, (1:ℝ)) = ((5:ℕ):ℝ) := by simp [K, ZMod.card]
  have h := Real.geom_mean_le_arith_mean (univ : Finset K) (fun _ => 1)
    (fun i => x i ^ 2 * x (i+1)^3) (by intros; norm_num)
    (by rw [hw]; norm_num) hz
  have perm : ∏ i, x (i+1) = ∏ i, x i := Equiv.prod_comp (Equiv.addRight (1:K)) x
  simp only [one_mul, hw, Real.rpow_one, Finset.prod_mul_distrib, Finset.prod_pow, perm] at h
  have hn : 0 ≤ ∏ i, x i := Finset.prod_nonneg (fun i _ => hx i)
  rw [← pow_add, Real.pow_rpow_inv_natCast hn (by decide : (2:ℕ)+3 ≠ 0)] at h
  norm_num at h
  linarith

theorem translate_sum (x : Point n → ℝ) (s : Point n) (j : K) :
    ∑ u, x (u+j • s)^2 * x (u+(j+1) • s)^3 = ∑ u, x u^2 * x (u+s)^3 := by
  simpa only [add_smul, one_smul, add_assoc, Equiv.coe_addRight] using
    Equiv.sum_comp (Equiv.addRight (j • s)) (fun u => x u^2 * x (u+s)^3)

theorem line_sum (x : Point n → ℝ) (hx : ∀ i, 0 ≤ x i) (s : Point n) :
    ∑ u, ∏ j : K, x (u+j • s) ≤ ∑ u, x u^2 * x (u+s)^3 := by
  have h := Finset.sum_le_sum (s:=univ)
    (fun u _ => cycle_mean (fun j => x (u+j • s)) (fun _ => hx _))
  rw [← Finset.mul_sum, sum_comm] at h
  simp_rw [translate_sum x s] at h
  rw [sum_const, card_univ, nsmul_eq_mul, show Fintype.card K = 5 from ZMod.card 5] at h
  norm_num at h
  linarith

theorem all_lines (x : Point n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ s, ∑ u, ∏ j : K, x (u+j • s) ≤ (∑ u, x u^2) * ∑ v, x v^3 := by
  apply le_trans (Finset.sum_le_sum fun s _ => line_sum x hx s)
  rw [sum_comm, Finset.sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro u _
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft u) (fun v => x v ^ 3)

def fourth (ψ : V n → ℂ) : ℝ := (∑ u, ‖expect ψ u‖^4) / (5:ℝ)^n

theorem lines_bound (ψ : V n → ℂ) (h : normalized ψ) :
    ∑ s, ∑ u, ∏ j : K, ‖expect ψ (u+j • s)‖ ≤ ((5:ℝ)^n)^2 * ((1+fourth ψ)/2) := by
  apply le_trans (all_lines (fun u => ‖expect ψ u‖) (fun _ => norm_nonneg _))
  have h3 : ∑ u, ‖expect ψ u‖^3 ≤
      ∑ u, (‖expect ψ u‖^2 + ‖expect ψ u‖^4)/2 := by
    apply Finset.sum_le_sum
    intro u _
    nlinarith [sq_nonneg (‖expect ψ u‖ - ‖expect ψ u‖^2)]
  rw [← Finset.sum_div, Finset.sum_add_distrib, second_moment ψ h] at h3
  rw [second_moment ψ h]
  apply le_trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  unfold fourth
  apply le_of_eq
  field_simp

#print axioms lines_bound
end Five
