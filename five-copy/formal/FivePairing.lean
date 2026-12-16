import FiveTransfer

/-! Bound the real part pointwise, keeping the two single-to-far cross terms. -/
noncomputable section
open scoped ComplexConjugate Classical
namespace Five
open Finset
variable {X : Type}

def credit (f : X → ℂ) (L : Finset X) (v : K → X) :=
  2 * restricted f (vacuum L) v ^2 + restricted f (lone L) v ^2 - ‖tensor f v‖^2

def transfer (f : X → ℂ) (L : Finset X) (v w : K → X) :=
  restricted f (lone L) v * restricted f (far L) w

lemma vacuum_credit (f : X → ℂ) (L : Finset X) (v : K → X) (h : vacuum L v) :
    credit f L v = ‖tensor f v‖^2 := by
  have hn : ¬ lone L v := by
    rintro ⟨i,hi,_⟩
    exact hi (h i)
  simp only [credit,restricted,if_pos h,if_neg hn]
  ring

lemma credit_nonpos (f : X → ℂ) (L : Finset X) (v : K → X) (h : ¬ vacuum L v) :
    credit f L v ≤ 0 := by
  by_cases hl : lone L v
  · simp [credit,restricted,h,hl]
  simp [credit,restricted,h,hl]

lemma transfer_nonneg (f : X → ℂ) (L : Finset X) (v w : K → X) :
    0 ≤ transfer f L v w := by
  unfold transfer restricted
  split_ifs <;> positivity

lemma local_pair (f : X → ℂ) (L : Finset X) (v w : K → X)
    (hv : vacuum L v ↔ vacuum L w) (h0 : vacuum L v → tensor f w = tensor f v)
    (h1 : lone L v → far L w) (h2 : lone L w → far L v) :
    credit f L v + credit f L w - 2 * transfer f L v w - 2 * transfer f L w v ≤
      2 * (tensor f v * conj (tensor f w)).re := by
  have hvw := transfer_nonneg f L v w
  have hwv := transfer_nonneg f L w v
  by_cases h : vacuum L v
  · rw [vacuum_credit f L v h,vacuum_credit f L w (hv.mp h),h0 h,← normmul,Complex.ofReal_re]
    linarith only [hvw,hwv]
  have hn := mt hv.mpr h
  have ha := credit_nonpos f L v h
  have hb := credit_nonpos f L w hn
  have hm := (abs_le.mp (Complex.abs_re_le_norm (tensor f v * conj (tensor f w)))).1
  rw [norm_mul,Complex.norm_conj] at hm
  by_cases hl : lone L v
  · have ht : transfer f L v w = ‖tensor f v‖ * ‖tensor f w‖ := by
      simp only [transfer, restricted, if_pos hl, if_pos (h1 hl)]
    linarith only [ha,hb,ht,hwv,hm]
  by_cases hr : lone L w
  · have ht : transfer f L w v = ‖tensor f w‖ * ‖tensor f v‖ := by
      simp only [transfer, restricted, if_pos hr, if_pos (h2 hr)]
    linarith only [ha,hb,ht,hvw,hm]
  have e1 : credit f L v = -‖tensor f v‖^2 := by simp [credit,restricted,h,hl]
  have e2 : credit f L w = -‖tensor f w‖^2 := by simp [credit,restricted,hn,hr]
  linarith only [hm,e1,e2,hvw,hwv,sq_nonneg (‖tensor f v‖ - ‖tensor f w‖)]

#print axioms local_pair
end Five
