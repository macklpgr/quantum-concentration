import FiveBits

/-! Exact success on the entire two-symbol family. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset

lemma raw_zero (ψ : State 1) (x : V 1) : raw ψ x 0 0 0 0 = ψ x ^ 5 := by
  simp [raw]
  ring

lemma moment_cross (ψ : State 1) (k : K) :
    scoreMoment ψ k = ∑ c, ∑ r, ∑ z, ∑ y, ∑ x, raw ψ x y z r c *
      conj (raw ψ (x+k • (r+c)) (y+k • c) z r c) := by
  unfold scoreMoment law
  simp only [Words,Fintype.sum_prod_type,first,second, read_score,mass]
  refine sum_congr rfl (fun c _ => ?_)
  refine sum_congr rfl (fun r _ => ?_)
  refine sum_congr rfl (fun z _ => ?_)
  have hp (a b : V 1) : k * score c r a b =
      pair a (k • (r+c)) + pair b (k • c) := by simp only [score,pair_smul',pair_add']; ring
  have hf := double_cross ψ c r z (k • (r+c)) (k • c)
  simp_rw [hp,Complex.ofReal_div, mul_comm (_ / _ : ℂ) (phase _), ← mul_div_assoc, ← sum_div]
  rw [hf]
  push_cast
  rw [mul_div_cancel_left₀ _ (by norm_num : ((5:ℂ)^1)^2 ≠ 0)]

lemma moment_bits {ψ : State 1} (h : bits ψ) (k : K) (hk : k ≠ 0) :
    scoreMoment ψ k = ((∑ x, ‖ψ x‖^10 : ℝ) : ℂ) := by
  rw [moment_cross]
  rw [Fintype.sum_eq_single (0 : V 1)]
  · rw [Fintype.sum_eq_single (0 : V 1)]
    · rw [Fintype.sum_eq_single (0 : V 1)]
      · rw [Fintype.sum_eq_single (0 : V 1)]
        · rw [Complex.ofReal_sum]
          apply sum_congr rfl
          intro x _
          simp only [add_zero,smul_zero,raw_zero]
          rw [← normmul,norm_pow, ← pow_mul]
        · intro y hy
          refine sum_eq_zero (fun x _ => ?_)
          rw [show raw ψ x y 0 0 0 = 0 by
              by_contra he
              exact hy (bits_constant h he).1,zero_mul]
      · intro z hz
        refine sum_eq_zero (fun y _ => sum_eq_zero (fun x _ => ?_))
        rw [show raw ψ x y z 0 0 = 0 by
            by_contra he
            exact hz (bits_constant h he).2.1,zero_mul]
    · intro r hr
      refine sum_eq_zero (fun z _ => sum_eq_zero (fun y _ => sum_eq_zero (fun x _ => ?_)))
      rw [show raw ψ x y z r 0 = 0 by
          by_contra he
          exact hr (bits_constant h he).2.2,zero_mul]
  · intro c hc
    refine sum_eq_zero (fun r _ => sum_eq_zero (fun z _ => sum_eq_zero (fun y _ =>
      sum_eq_zero (fun x _ => ?_))))
    by_cases ha : raw ψ x y z r c = 0
    · rw [ha, zero_mul]
    have hb : raw ψ (x+k • (r+c)) (y+k • c) z r c = 0 := by
      by_contra he
      exact (smul_ne_zero hk hc) (bits_slope h ha he)
    rw [hb,map_zero,mul_zero]

theorem success_bits {ψ : State 1} (h : bits ψ) (hn : normalized ψ) :
    success ψ = (4/5 : ℝ) * (1 - ∑ x, ‖ψ x‖^10) := by
  have h0 : scoreMoment ψ 0 = 1 := by
    simpa only [scoreMoment, law, zero_mul, AddChar.map_zero_eq_one,mul_one] using law_one ψ hn
  have hs := score_total ψ hn
  rw [show (univ : Finset K) = {0,1,2,3,4} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    h0, Complex.one_re, moment_bits h 1 (by decide),moment_bits h 2 (by decide),
    moment_bits h 3 (by decide),moment_bits h 4 (by decide),Complex.ofReal_re] at hs
  linarith

def balanced : State 1 := fun x => if bit (x 0) then (1+Complex.I)/2 else 0

lemma half_energy (x : K) : ‖balanced (single x)‖^2 = if bit x then (1:ℝ)/2 else 0 := by
  simp only [balanced,single_val]
  split_ifs
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  simp

lemma balanced_bits : bits balanced := by
  intro x hx
  by_contra h
  exact hx (if_neg (show ¬bit (x 0) from h))

lemma balanced_normalized : normalized balanced := by
  unfold normalized
  rw [← Equiv.sum_comp single, show (univ : Finset K) = {0,1,2,3,4} by decide,
    sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_singleton]
  simp only [half_energy]
  norm_num [show bit 0 by decide,show bit 1 by decide, show ¬bit 2 by decide,
    show ¬bit 3 by decide,show ¬bit 4 by decide]

theorem balanced_probability : success balanced = 3/4 := by
  rw [success_bits balanced_bits balanced_normalized, ← Equiv.sum_comp single,
    show (univ : Finset K) = {0,1,2,3,4} by decide, sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp only [show (10:ℕ) = 2*5 by decide, pow_mul, half_energy]
  norm_num [show bit 0 by decide,show bit 1 by decide, show ¬bit 2 by decide,
    show ¬bit 3 by decide,show ¬bit 4 by decide]

#print axioms success_bits
#print axioms balanced_probability
end Five
