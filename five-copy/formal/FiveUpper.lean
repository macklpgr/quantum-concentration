import FiveCross

/-! Rejected amplitudes carry the entire overlap with a stabilizer power. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

def failpart (ψ : State n) (o : Words n) : ℂ :=
  if bracket (first o) (second o) = 0 then image5 ψ o else 0

lemma fail_cross (ψ : State n) {g : State n} (hg : stabilizer g) :
    ∑ o, image5 g o * conj (failpart ψ o) = ((5:ℂ)^n)^2 * ov ψ g ^ 5 := by
  rw [← image_cross]
  apply sum_congr rfl
  rintro ⟨c,r,z,b,a⟩ _
  simp only [failpart,first,second,read_score,image5]
  by_cases h : fourier phase g c r z a b = 0
  · simp [h]
  simp [rejected hg h]

lemma fail_energy (ψ : State n) (hn : normalized ψ) :
    ∑ o, ‖failpart ψ o‖^2 = ((5:ℝ)^n)^2 * (1-success ψ) := by
  rw [mul_sub,mul_one,eq_sub_iff_add_eq]
  have he := image_energy ψ
  rw [show energy ψ = 1 from hn, one_pow,mul_one] at he
  conv_rhs => rw [← he]
  unfold success
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro o _
  have hm : mass ψ o = ‖image5 ψ o‖^2/((5:ℝ)^n)^2 := by
    rcases o with ⟨c,r,z,b,a⟩
    rfl
  rw [hm]
  unfold failpart
  split_ifs
  · simp
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0),zero_add,mul_div_cancel₀ _ (by positivity)]

theorem success_le_one (ψ : State n) (hn : normalized ψ) : success ψ ≤ 1 := by
  have he : 0 ≤ ∑ o, ‖failpart ψ o‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [fail_energy ψ hn] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (by positivity))

theorem power_bound (ψ : State n) (hn : normalized ψ) {g : State n} (hg : stabilizer g) :
    (‖ov ψ g‖^2 / energy g)^5 ≤ 1 - success ψ := by
  have hm := (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le univ (fun o => image5 g o * conj (failpart ψ o))) 2)
  simp only [fail_cross ψ hg, norm_mul,Complex.norm_conj] at hm
  have he := hm.trans (sum_mul_sq_le_sq_mul_sq univ (fun o => ‖image5 g o‖)
    (fun o => ‖failpart ψ o‖))
  rw [image_energy,fail_energy ψ hn,norm_pow,norm_pow,norm_pow,
    show ‖(5:ℂ)‖ = (5:ℝ) by norm_num] at he
  rw [div_pow,div_le_iff₀ (pow_pos (energy_pos hg.1) 5)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((5:ℝ)^n)^4)
  linarith

theorem upper (ψ : State n) (hn : normalized ψ) : success ψ ≤ 5 * (1-fidelity ψ) := by
  have h : fidelity ψ ≤ 1 - success ψ / 5 := by
    apply csSup_le ⟨0, Set.mem_insert _ _⟩
    intro x hx
    rcases hx with hx|⟨g,hg,rfl⟩
    · rw [hx]
      linarith [success_le_one ψ hn]
    have ha : 0 ≤ ‖ov ψ g‖^2 / energy g := div_nonneg (sq_nonneg _) (energy_nonneg g)
    have hb := one_add_mul_le_pow (by linarith : -2 ≤ ‖ov ψ g‖^2 / energy g - 1) 5
    rw [add_sub_cancel] at hb
    norm_num at hb
    linarith [power_bound ψ hn hg]
  linarith

#print axioms power_bound
#print axioms upper
end Five
