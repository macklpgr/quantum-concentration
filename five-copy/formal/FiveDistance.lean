import FiveFidelity

/-! From the fourth moment to the success probability of the five-copy test. -/
noncomputable section
namespace Five
open Finset
variable {n : ℕ}

theorem fourth_distance (ψ : State n) (hn : normalized ψ) :
    1 - fidelity ψ ≤ 3 * (1 - fourth ψ) := by
  classical
  let S := univ.filter (fun u => 2/3 < ‖expect ψ u‖^2)
  have hs : isotropic S := by
    intro u hu v hv
    exact clash ψ hn u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
  obtain ⟨L,hsub,h⟩ := extend hs
  have he : (∑ u, (‖expect ψ u‖^2 - (if u ∈ L then ‖expect ψ u‖^2 else 0))) ≤
      ∑ u, 3 * (‖expect ψ u‖^2 - ‖expect ψ u‖^4) := by
    apply sum_le_sum
    intro u _
    by_cases hu : u ∈ L
    · rw [if_pos hu]
      have hb : ‖expect ψ u‖^2 ≤ 1 := by
        nlinarith [expect_le_one ψ hn u,norm_nonneg (expect ψ u)]
      nlinarith [mul_nonneg (sq_nonneg ‖expect ψ u‖) (sub_nonneg.mpr hb)]
    · rw [if_neg hu]
      have hb : ‖expect ψ u‖^2 ≤ 2/3 :=
        le_of_not_gt (fun hh => hu (hsub (mem_filter.mpr ⟨mem_univ _,hh⟩)))
      nlinarith [mul_nonneg (sq_nonneg ‖expect ψ u‖) (sub_nonneg.mpr hb)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter,filter_mem_eq_inter, univ_inter,
    ← Finset.mul_sum, Finset.sum_sub_distrib,second_moment ψ hn] at he
  have hp : 0 < (5:ℝ)^n := by positivity
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,sub_mul,sub_mul,show fourth ψ * 5^n = ∑ u, ‖expect ψ u‖ ^ 4 from div_mul_cancel₀ _ hp.ne']
  linarith [commuting_bound h ψ hn]

theorem distance_success (ψ : State n) (hn : normalized ψ) :
    (2/15 : ℝ) * (1 - fidelity ψ) ≤ success ψ := by
  linarith [fourth_distance ψ hn,success_fourth ψ hn]

#print axioms distance_success
end Five
