import FiveShift

/-! A collision threshold for commuting punctured lines. The proof here
uses rational weighted Cauchy estimates to avoid trigonometric constants. -/
noncomputable section
namespace Five
open Finset
variable {n : ℕ}

lemma split_sq (x y : ℝ) : (x+y)^2 ≤ (22/15)*x^2 + (22/7)*y^2 := by
  nlinarith [sq_nonneg (7*x-15*y)]

lemma triple_sq (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

lemma tail_count (a b c d : ℝ) :
    (a*b + b*c + c*d)^2 + (a*c + b*d + d*a)^2 ≤
    (3/2)*((a^2+b^2+c^2+d^2)^2 - ((a^2)^2+(b^2)^2+(c^2)^2+(d^2)^2)) := by
  linarith [triple_sq (a*b) (b*c) (c*d),triple_sq (a*c) (b*d) (d*a)]

lemma tail_collision (a b c d : ℝ) :
    (a^2+b^2+c^2+d^2)^2 ≤ 4*((a^2)^2+(b^2)^2+(c^2)^2+(d^2)^2) := by
  linarith [sq_nonneg (a^2-b^2), sq_nonneg (a^2-c^2),sq_nonneg (a^2-d^2),
    sq_nonneg (b^2-c^2), sq_nonneg (b^2-d^2), sq_nonneg (c^2-d^2)]

lemma rational_clash (s C : ℝ) (hs : 1/2 ≤ s) (hs' : s ≤ 1)
    (hc : 19/35 ≤ C) (ht : (1-s)^2 ≤ 4 * (C - s^2)) :
    22/15*(s*(1-s)) + 22/7 * (3/4 * ((1-s)^2 - (C-s^2))) ≤ 3/7 := by
  by_cases h : s ≤ 7237/10000
  · have hr : 1999/10000 ≤ s*(1-s) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]
    linarith
  · have hr : s*(1-s) ≤ 1/5 := by nlinarith [sq_nonneg (s-7237/10000)]
    have ha : (1-s)^2 ≤ (2763/10000)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr (le_of_not_ge h))]
    linarith

theorem correlation_clash (a : K → ℝ)
    (hm : ∀ i, a i ^ 2 ≤ a 0 ^ 2)
    (ht : (∑ i, a i ^ 2) = 1)
    (hc : 19/35 ≤ ∑ i, (a i ^ 2)^2) :
    ((∑ i, a i * a (i+1))^2 + (∑ i, a i * a (i+2))^2)/2 ≤ 3/7 := by
  have hsum : (∑ i, (a i ^ 2)^2) ≤ a 0 ^ 2 := by
    have h := Finset.sum_le_sum (s:=univ)
      (fun i _ => mul_le_mul_of_nonneg_left (hm i) (sq_nonneg (a i)))
    simp_rw [← pow_two] at h
    rw [← Finset.sum_mul,ht,one_mul] at h
    exact h
  have hs : a 0 ^ 2 ≤ 1 := by
    rw [← ht]
    exact single_le_sum (fun i _ => sq_nonneg (a i)) (mem_univ (0:K))
  have ht' : a 1^2+a 2^2+a 3^2+a 4^2 = 1 - a 0^2 := by
    rw [five_sum] at ht
    linarith
  have htail := tail_collision (a 1) (a 2) (a 3) (a 4)
  rw [ht'] at htail
  have hbound := rational_clash (a 0^2) (∑ i, (a i ^ 2)^2) (by linarith) hs hc
    (by rw [five_sum]; linarith)
  apply le_trans _ hbound
  have h0 : (a 0*(a 1+a 4))^2 + (a 0*(a 2+a 3))^2 ≤ 2*(a 0^2*(1-a 0^2)) := by
    rw [← ht']
    linarith [sq_nonneg (a 0*(a 1-a 4)),sq_nonneg (a 0*(a 2-a 3))]
  have h1 := tail_count (a 1) (a 2) (a 3) (a 4)
  rw [ht'] at h1
  have h2 := split_sq (a 0*(a 1+a 4)) (a 1*a 2+a 2*a 3+a 3*a 4)
  have h3 := split_sq (a 0*(a 2+a 3)) (a 1*a 3+a 2*a 4+a 4*a 1)
  simp only [five_sum,show (0:K)+1 = 1 by decide,show (1:K)+1 = 2 by decide,
    show (2:K)+1 = 3 by decide,show (3:K)+1 = 4 by decide,show (4:K)+1 = 0 by decide,
    show (0:K)+2 = 2 by decide,show (1:K)+2 = 3 by decide,show (2:K)+2 = 4 by decide,
    show (3:K)+2 = 0 by decide,show (4:K)+2 = 1 by decide]
  linarith only [h0,h1,h2,h3]

theorem pair_clash (ψ : State n) (hn : normalized ψ) (v w : Point n)
    (hv : 3/7 < pairMean ψ v) (hw : 3/7 < pairMean ψ w) : bracket v w = 0 := by
  by_contra h
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (univ : Finset K)
    (massMode ψ v) (univ_nonempty)
  obtain ⟨_,hm,ht,hc⟩ := roots_profile ψ hn v j (bracket v w) h (fun i => hj i (mem_univ i))
  have h0 := correlation_clash _ hm ht (by linarith)
  have h1 := scale_correlation ψ v w h j 1
  rw [one_smul] at h1
  have h2 := scale_correlation ψ v w h j 2
  unfold pairMean at hw
  linarith only [h0,hw,pow_le_pow_left₀ (norm_nonneg _) h1 2,pow_le_pow_left₀ (norm_nonneg _) h2 2]

#print axioms correlation_clash
#print axioms pair_clash
end Five
