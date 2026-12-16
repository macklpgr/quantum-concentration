import FiveCollision

/-! Variation along a punctured Weyl line, via self-duality. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

lemma phase_spread (t : K) (ht : t ≠ 0) :
    |(phase t).re - (phase (2*t)).re| = Real.sqrt 5 / 2 := by
  have h := sum_phase t
  have h3 : (3:K)*t = -(t+t) := by linear_combination t * five_zero
  have h4 : (4:K)*t = -t := by linear_combination t * five_zero
  rw [if_neg ht,five_sum,zero_mul,one_mul,AddChar.map_zero_eq_one,h3,h4,two_mul,
    ← phase_conj, ← phase_conj] at h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re, Complex.conj_re] at hr
  have hs := Complex.normSq_eq_norm_sq (phase t)
  rw [Complex.normSq_apply,phase_norm] at hs
  have hd : (phase (t+t)).re = 2 * (phase t).re^2 - 1 := by
    rw [AddChar.map_add_eq_mul,Complex.mul_re]
    linarith
  rw [two_mul]
  apply (pow_left_inj₀ (abs_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [sq_abs,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have h1 : (phase (t+t)).re = -1/2-(phase t).re := by linarith
  rw [h1]
  linarith

lemma dual_real (ψ : State n) (v : Point n) :
    ∑ u, (phase (bracket u v)).re * ‖expect ψ u‖^2 = (5:ℝ)^n * ‖expect ψ v‖^2 := by
  have h := congrArg Complex.re (self_dual ψ v)
  rw [show (5:ℂ)^n = ↑((5:ℝ)^n) by push_cast; rfl] at h
  simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] using h

theorem spread (ψ : State n) (hn : normalized ψ) (v : Point n) :
    5 * (‖expect ψ v‖^2 - ‖expect ψ ((2:K) • v)‖^2)^2 ≤ 4 * (1-pairMean ψ v)^2 := by
  have h : (5:ℝ)^n * |‖expect ψ v‖^2 - ‖expect ψ ((2:K) • v)‖^2| ≤
      Real.sqrt 5 / 2 * ((5:ℝ)^n - ∑ u,
        if bracket u v = 0 then ‖expect ψ u‖^2 else 0) := by
    rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 5^n), ← abs_mul]
    simp only [abs_of_nonneg (by positivity : (0:ℝ) ≤ 5^n)]
    rw [mul_sub, ← dual_real, ← dual_real, ← sum_sub_distrib]
    conv_rhs => rw [← second_moment ψ hn, ← sum_sub_distrib, Finset.mul_sum]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro u _
    rw [bracket_smul', ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖expect ψ u‖)]
    by_cases hu : bracket u v = 0
    · simp [hu]
    rw [if_neg hu,sub_zero,phase_spread _ hu]
  have h1 : |‖expect ψ v‖^2 - ‖expect ψ ((2:K) • v)‖^2| ≤
      Real.sqrt 5 * 2/5 * (1-pairMean ψ v) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (5:ℝ)^n)
    linarith only [h,congrArg (fun x : ℝ => Real.sqrt 5 * x) (commute_mass ψ hn v)]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs,mul_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at h2
  linarith

#print axioms spread
end Five
