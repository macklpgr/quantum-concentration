import FiveSpread

/-! A polynomial proof of the two-number estimate, with rational splits.
The spread hypothesis is the last result in FiveSpread. -/
noncomputable section
namespace Five

private lemma cube_aux (x y b : ℝ) (hb : 2*b=x^2+y^2) :
    (x^3+y^3)^2 + (x*y)^2*(x-y)^2 =
      4*b*(b^2+((x^2-y^2)/2)^2) := by
  rw [show b = (x^2+y^2)/2 by linarith]
  ring

private lemma cube_mid (x y b : ℝ) (hb : 2*b=x^2+y^2)
    (he : 5*(x^2-y^2)^2 ≤ 4*(1-b)^2)
    (h1 : 1/3 ≤ b) (h2 : b ≤ 2/5) :
    (x^3+y^3)^2 ≤ (12/5)*b^2 := by
  have h3 : b^2+((x^2-y^2)/2)^2 ≤ 3/5*b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  linarith only [cube_aux x y b hb,sq_nonneg ((x*y)*(x-y)),
    mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ b)]

private lemma cube_large (x y b : ℝ) (hb : 2*b=x^2+y^2)
    (he : 5*(x^2-y^2)^2 ≤ 4*(1-b)^2)
    (h1 : 2/5 ≤ b) (h2 : b ≤ 3/7) :
    (x^3+y^3)^2 ≤ (16/7)*b^2 := by
  have h : 0 ≤ b := by linarith
  have hb' : b = (x^2+y^2)/2 := by linarith
  have hp : b^2/2 ≤ (x*y)^2 := by
    have hp' : (x*y)^2 = b^2-((x^2-y^2)/2)^2 := by rw [hb']; ring
    have h1' : 1-b ≤ 3*b/2 := by linarith
    linarith only [he,hp',pow_le_pow_left₀ (by linarith : 0 ≤ 1-b) h1' 2, sq_nonneg b]
  have hq : ((x^2-y^2)/2)^2 ≤ b*(x-y)^2 := by
    rw [hb']
    linarith only [sq_nonneg ((x-y)^2)]
  have hr : (b/2)*((x^2-y^2)/2)^2 ≤ (x*y)^2*(x-y)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ b/2),
      mul_le_mul_of_nonneg_right hp (sq_nonneg (x-y))]
  have hs : b^2+7/8*((x^2-y^2)/2)^2 ≤ 4/7*b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  linarith only [cube_aux x y b hb,hr,mul_le_mul_of_nonneg_left hs h]

theorem grouped_scalar (x y b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 2*b=x^2+y^2)
    (he : 5*(x^2-y^2)^2 ≤ 4*(1-b)^2) (hle : b ≤ 3/7) :
    (2+3*b)*(x^3+y^3) ≤ 5*b := by
  have h : 0 ≤ b := by nlinarith
  by_cases h1 : b ≤ 1/3
  · have hx' : x ≤ 5/6 := by nlinarith [sq_nonneg y]
    have hy' : y ≤ 5/6 := by nlinarith [sq_nonneg x]
    have hs : x^3+y^3 ≤ 5/3*b := by
      linarith [mul_le_mul_of_nonneg_right hx' (sq_nonneg x),
        mul_le_mul_of_nonneg_right hy' (sq_nonneg y)]
    apply le_trans (mul_le_mul_of_nonneg_right (by linarith : 2+3*b ≤ 3) (by positivity))
    linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  by_cases h2 : b ≤ 2/5
  · have hk : (2+3*b)^2 ≤ (16/5)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    apply le_trans (mul_le_mul hk (cube_mid x y b hb he (le_of_not_ge h1) h2)
      (sq_nonneg _) (by positivity))
    linarith [sq_nonneg b]
  · have hk : (2+3*b)^2 ≤ (23/7)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    apply le_trans (mul_le_mul hk (cube_large x y b hb he (le_of_not_ge h2) hle)
      (sq_nonneg _) (by positivity))
    linarith [sq_nonneg b]

#print axioms grouped_scalar
end Five
