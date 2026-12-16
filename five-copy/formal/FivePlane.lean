import FiveExample

/-! Averaging the four nontrivial characters of the score. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

theorem five_sum {M : Type} [AddCommMonoid M] (f : K → M) :
    ∑ j, f j = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  rw [show (univ : Finset K) = {0,1,2,3,4} by decide]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]

lemma invertible_slope (k : K) (hk : k ≠ 0) (s u : Point n) (ψ : State n) :
    (∏ j : K, expect ψ (u+j • (k • s))) = ∏ j : K, expect ψ (u+j • s) := by
  simpa only [← mul_smul, Equiv.coe_mulRight] using
    Equiv.prod_comp (Equiv.mulRight₀ k hk) (fun j => expect ψ (u+j • s))

lemma score_const (ψ : State n) (k : K) (hk : k ≠ 0) :
    scoreMoment ψ k = scoreMoment ψ 1 := by
  apply mul_left_cancel₀ (by norm_num : ((5:ℂ)^n)^2 ≠ 0)
  rw [inversion, inversion]
  simp_rw [invertible_slope k hk,one_smul]

lemma exact_moment (ψ : State n) (hn : normalized ψ) :
    5 * success ψ = 4 * (1 - (scoreMoment ψ 1).re) := by
  have h0 : scoreMoment ψ 0 = 1 := by
    simpa only [scoreMoment, law, zero_mul, AddChar.map_zero_eq_one,mul_one] using law_one ψ hn
  have h := score_total ψ hn
  rw [five_sum, h0, Complex.one_re, score_const ψ 2 (by decide),
    score_const ψ 3 (by decide), score_const ψ 4 (by decide)] at h
  linarith
#print axioms exact_moment

def lineValue (ψ : State n) (u s : Point n) :=
  ∏ j : K, expect ψ (u+j • s)

def symWeight (u s : Point n) : ℝ := if bracket u s = 0 then 4 else 1

lemma bracket_smul' (u s : Point n) (k : K) :
    bracket u (k • s) = k * bracket u s := by
  rw [bracket_anti, bracket_smul, bracket_anti s, mul_neg, neg_neg]

lemma slope_inversion (ψ : State n) (k : K) (hk : k ≠ 0) :
    ((5:ℂ)^n)^2 * scoreMoment ψ 1 =
      ∑ s : Point n, ∑ u, phase (k * (-bracket u s)) * lineValue ψ u s := by
  rw [inversion, ← Equiv.sum_comp (Equiv.smulRight (β:=Point n) hk)]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro u _
  change phase (-bracket u (k • s)) * (∏ j : K, expect ψ (u+j • ((1:K) • (k • s)))) = _
  rw [one_smul, invertible_slope k hk, bracket_smul',mul_neg]
  rfl

def fourPhase (t : K) : ℂ :=
  phase (1*t) + (phase (2*t) + (phase (3*t) + phase (4*t)))

lemma weight_norm (u s : Point n) : ‖fourPhase (-bracket u s)‖ = symWeight u s := by
  have h := sum_phase (-bracket u s)
  rw [five_sum, zero_mul, AddChar.map_zero_eq_one] at h
  simp only [neg_eq_zero] at h
  change 1 + fourPhase (-bracket u s) = _ at h
  unfold symWeight
  split_ifs at h ⊢
  · rw [show fourPhase (-bracket u s) = 4 by linear_combination h]
    norm_num
  · rw [show fourPhase (-bracket u s) = -1 by linear_combination h]
    norm_num

lemma weighted_moment (ψ : State n) :
    4 * ((5:ℂ)^n)^2 * scoreMoment ψ 1 =
      ∑ s : Point n, ∑ u, fourPhase (-bracket u s) * lineValue ψ u s := by
  simp only [fourPhase,add_mul,Finset.sum_add_distrib]
  rw [← slope_inversion ψ 1 (by decide),← slope_inversion ψ 2 (by decide),
    ← slope_inversion ψ 3 (by decide),← slope_inversion ψ 4 (by decide)]
  ring

lemma weighted_lines (x : Point n → ℝ) (hx : ∀ i, 0 ≤ x i) (s : Point n) :
    (∑ u, symWeight u s * ∏ j : K, x (u+j • s)) ≤
    ∑ u, symWeight u s * (x u^2 * x (u+s)^3) := by
  have tr (j : K) :
      ∑ u, symWeight u s * (x (u+j • s)^2 * x (u+(j+1) • s)^3) =
      ∑ u, symWeight u s * (x u^2 * x (u+s)^3) := by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (j • s))]
    apply sum_congr rfl
    intro u _
    have hb : bracket (u+j • s) s = bracket u s := by
      rw [bracket_anti, bracket_add,bracket_smul',bracket_same,mul_zero,add_zero,bracket_anti s,
        neg_neg]
    simp only [symWeight,Equiv.coe_addRight, hb, add_smul, one_smul, add_assoc]
  have h := Finset.sum_le_sum (s:=univ) (fun u _ => mul_le_mul_of_nonneg_left
    (cycle_mean (fun j => x (u+j • s)) (fun _ => hx _))
    (by unfold symWeight; split <;> norm_num : 0 ≤ symWeight u s))
  simp only [mul_left_comm (symWeight _ _) (5:ℝ), Finset.mul_sum] at h
  conv_lhs at h => rw [← Finset.mul_sum]
  conv_rhs at h => rw [sum_comm]
  simp_rw [tr] at h
  rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card K = 5 from ZMod.card 5] at h
  norm_num at h
  linarith

lemma weighted_bound (ψ : State n) :
    4 * ((5:ℝ)^n)^2 * (scoreMoment ψ 1).re ≤
    ∑ v, (∑ u, symWeight u v * ‖expect ψ u‖^2) * ‖expect ψ v‖^3 := by
  have hi := Complex.re_le_norm (scoreMoment ψ 1)
  apply le_trans (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [show 4*((5:ℝ)^n)^2*‖scoreMoment ψ 1‖ = ‖4*((5:ℂ)^n)^2*scoreMoment ψ 1‖ by
    simp only [norm_mul,norm_pow]; norm_num,weighted_moment]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (b:=∑ s, ∑ u, symWeight u s * (‖expect ψ u‖^2 * ‖expect ψ (u+s)‖^3))
  · apply sum_le_sum
    intro s _
    apply le_trans (norm_sum_le _ _)
    simp only [norm_mul,weight_norm,lineValue,norm_prod]
    exact weighted_lines (fun u => ‖expect ψ u‖) (fun _ => norm_nonneg _) s
  apply le_of_eq
  simp_rw [Finset.sum_mul]
  rw [sum_comm, sum_comm (s:=univ) (t:=univ) (f:=fun v u =>
    symWeight u v * ‖expect ψ u‖^2 * ‖expect ψ v‖^3)]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft u)]
  simp only [symWeight, Equiv.coe_addLeft,bracket_add,bracket_same,zero_add,mul_assoc]

#print axioms weighted_bound
end Five
