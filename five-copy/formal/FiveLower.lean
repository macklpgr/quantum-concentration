import FiveScalar

/-! Full uniform lower bound in terms of squared stabilizer fidelity. -/
noncomputable section
namespace Five
open Finset
variable {n : ℕ}

def charge (ψ : State n) (v : Point n) := (2 + 3*pairMean ψ v) * ‖expect ψ v‖^3

def inside (ψ : State n) (L : Finset (Point n)) (v : Point n) :=
  if v ∈ L then ‖expect ψ v‖^2 else 0

lemma double_pair (ψ : State n) (v : Point n) :
    pairMean ψ ((2:K) • v) = pairMean ψ v := by
  unfold pairMean
  rw [smul_smul,show (2:K)*2 = -1 by decide, neg_smul, one_smul,expect_neg,add_comm]

lemma charge_single (ψ : State n) (hn : normalized ψ) (v : Point n) :
    charge ψ v ≤ 5 * ‖expect ψ v‖^2 := by
  have hb : pairMean ψ v ≤ 1 := by
    unfold pairMean
    linarith [pow_le_pow_left₀ (norm_nonneg _) (expect_le_one ψ hn v) 2,
      pow_le_pow_left₀ (norm_nonneg _) (expect_le_one ψ hn ((2:K) • v)) 2]
  unfold charge
  apply le_trans (mul_le_mul_of_nonneg_right (by linarith : 2+3*pairMean ψ v ≤ 5)
    (by positivity))
  linarith [mul_le_mul_of_nonneg_right (expect_le_one ψ hn v) (sq_nonneg ‖expect ψ v‖)]

lemma charge_double (ψ : State n) (hn : normalized ψ) {L : Finset (Point n)}
    (hl : full L) (hb : ∀ v, 3/7 < pairMean ψ v → v ∈ L) (v : Point n) :
    2*(charge ψ v + charge ψ ((2:K) • v)) ≤
      5*(‖expect ψ v‖^2+inside ψ L v + (‖expect ψ ((2:K) • v)‖^2+inside ψ L ((2:K) • v))) := by
  unfold inside
  by_cases h : v ∈ L
  · have hd : (2:K) • v ∈ L := by
      rw [two_smul]
      exact hl.add h h
    rw [if_pos h,if_pos hd]
    linarith [charge_single ψ hn v,charge_single ψ hn ((2:K) • v)]
  have hd : (2:K) • v ∉ L := by
    intro hh
    have h1 : (2:K) • ((2:K) • v) ∈ L := by rw [two_smul]; exact hl.add hh hh
    rw [smul_smul,show (2:K)*2 = -1 by decide,neg_smul,one_smul] at h1
    exact h (by simpa using hl.neg h1)
  rw [if_neg h,if_neg hd]
  have he := grouped_scalar _ _ (pairMean ψ v) (norm_nonneg _) (norm_nonneg _)
    (by unfold pairMean; ring) (spread ψ hn v) (le_of_not_gt (mt (hb v) h))
  unfold charge
  rw [double_pair]
  unfold pairMean at *
  linarith

theorem fidelity_lower (ψ : State n) (hn : normalized ψ) :
    (2/5 : ℝ) * (1-fidelity ψ) ≤ success ψ := by
  let S := univ.filter (fun v => 3/7 < pairMean ψ v)
  have hs : isotropic S := by
    intro v hv w hw
    exact pair_clash ψ hn v w (mem_filter.mp hv).2 (mem_filter.mp hw).2
  obtain ⟨L, hsub, hl⟩ := extend hs
  have hb (v : Point n) (hv : 3/7 < pairMean ψ v) : v ∈ L :=
    hsub (mem_filter.mpr ⟨mem_univ _,hv⟩)
  have hd := sum_le_sum (s:=univ) (fun v _ => charge_double ψ hn hl hb v)
  have e (g : Point n → ℝ) : ∑ v, g ((2:K) • v) = ∑ v, g v :=
    Equiv.sum_comp (Equiv.smulRight (β:=Point n) (by decide : (2:K) ≠ 0)) g
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,
    e (charge ψ), e (fun v => ‖expect ψ v‖^2 + inside ψ L v),
    sum_add_distrib,second_moment ψ hn] at hd
  have hi : ∑ v, inside ψ L v ≤ fidelity ψ * (5:ℝ)^n := by
    unfold inside
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    exact commuting_bound hl ψ hn
  have ht : 2*(scoreMoment ψ 1).re ≤ 1+fidelity ψ := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (5:ℝ)^n)
    unfold charge at hd
    linarith only [hd,hi,pair_estimate ψ hn]
  linarith [exact_moment ψ hn]

#print axioms fidelity_lower
end Five
