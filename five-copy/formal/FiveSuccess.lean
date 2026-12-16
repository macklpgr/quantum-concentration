import FiveAverage

/-! Fourier inversion of the cyclic score and the resulting quantitative lower bound. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

@[simp] theorem bracket_smul (k : K) (s u : Point n) :
    bracket (k • s) u = k * bracket s u := by
  simp only [bracket,Prod.smul_fst,Prod.smul_snd,pair_smul,pair_smul',mul_sub]

theorem bracket_shift (u s h : Point n) :
    bracket u s - bracket u h = bracket u (s-h) := by
  simp only [bracket,Prod.fst_sub,Prod.snd_sub,pair_sub',pair_sub]
  ring

@[simp] lemma bracket_zero (u : Point n) : bracket 0 u = 0 := by
  simp [bracket]

lemma pair_sum_neg (u : V n) :
    ∑ x : V n, phase (-pair u x) = if u=0 then (5:ℂ)^n else 0 := by
  simp_rw [pair_swap u, ← pair_neg']
  simp only [sum_pair, neg_eq_zero]

lemma delta (s h : Point n) :
    ∑ u, phase (bracket u s - bracket u h) =
      if s=h then ((5:ℂ)^n)^2 else 0 := by
  simp_rw [bracket_shift]
  rw [Fintype.sum_prod_type]
  simp only [bracket, sub_eq_add_neg, AddChar.map_add_eq_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_pair, pair_sum_neg]
  rcases s with ⟨s₁,s₂⟩
  rcases h with ⟨h₁,h₂⟩
  simp only [← sub_eq_add_neg, Prod.fst_sub, Prod.snd_sub, sub_eq_zero, Prod.mk.injEq]
  split_ifs <;> simp_all [pow_two]

theorem law_one (ψ : V n → ℂ) (hn : normalized ψ) :
    (∑ o : Words n, (mass ψ o : ℂ)) = 1 := by
  have ha : expect ψ 0 = 1 := by
    have hh : ∑ x, (↑(‖ψ x‖^2) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, show ∑ x, ‖ψ x‖^2 = 1 from hn, Complex.ofReal_one]
    simpa only [expect, Prod.fst_zero, Prod.snd_zero, zero_pair, add_zero,
      AddChar.map_zero_eq_one, one_mul, normmul] using hh
  simpa only [law, bracket_zero,zero_add, AddChar.map_zero_eq_one,mul_one,smul_zero,ha,
    prod_const_one] using joint_moments ψ 0 0

def scoreMoment (ψ : V n → ℂ) (k : K) : ℂ :=
  law ψ (fun s h => phase (k * bracket s h))

theorem inversion (ψ : V n → ℂ) (k : K) :
    ((5:ℂ)^n)^2 * scoreMoment ψ k =
      ∑ s : Point n, ∑ u, phase (-bracket u s) * ∏ j : K, expect ψ (u+j • (k • s)) := by
  simp_rw [← joint_moments, law, Finset.mul_sum]
  rw [show (∑ s : Point n, ∑ u : Point n,
      ∑ o : Words n, phase (-bracket u s) * ((mass ψ o : ℂ) *
        phase (bracket u (first o) + bracket (k • s) (second o)))) =
      ∑ o : Words n, ∑ s : Point n, ∑ u : Point n,
        phase (-bracket u s) * ((mass ψ o : ℂ) *
          phase (bracket u (first o) + bracket (k • s) (second o))) from by
        conv_lhs => enter [2,s]; rw [sum_comm]
        rw [sum_comm]]
  unfold scoreMoment law
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro o _
  symm
  have ha (s : Point n) : (∑ u, phase (-bracket u s) * ((mass ψ o : ℂ) *
      phase (bracket u (first o) + bracket (k • s) (second o)))) =
      (if first o = s then ((5:ℂ)^n)^2 else 0) * ((mass ψ o : ℂ) *
      phase (k * bracket s (second o))) := by
    rw [← delta, Finset.sum_mul]
    apply sum_congr rfl
    intro u _
    simp only [bracket_smul, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [ha, ite_mul, zero_mul]
  rw [Fintype.sum_ite_eq]

theorem scoreMoment_bound (ψ : V n → ℂ) (hn : normalized ψ) (k : K) (hk : k ≠ 0) :
    (scoreMoment ψ k).re ≤ (1+fourth ψ)/2 := by
  apply le_trans (Complex.re_le_norm _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((5:ℝ)^n)^2)
  have hw : ((5:ℝ)^n)^2 * ‖scoreMoment ψ k‖ =
      ‖((5:ℂ)^n)^2 * scoreMoment ψ k‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    norm_num
  rw [hw, inversion]
  apply le_trans (norm_sum_le _ _)
  have hl := lines_bound ψ hn
  rw [← Equiv.sum_comp (Equiv.smulRight (β:=Point n) hk)] at hl
  apply le_trans _ hl
  apply Finset.sum_le_sum
  intro s _
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro u _
  simp only [norm_mul, phase_norm, one_mul, norm_prod]
  exact le_rfl

theorem score_total (ψ : V n → ℂ) (hn : normalized ψ) :
    ∑ k, (scoreMoment ψ k).re = 5*(1-success ψ) := by
  have h : ∑ k, scoreMoment ψ k = (5:ℂ)*(1-(success ψ:ℂ)) := by
    unfold scoreMoment law success
    rw [sum_comm, Complex.ofReal_sum]
    conv_rhs => arg 2; arg 1; rw [← law_one ψ hn]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply sum_congr rfl
    intro o _
    rw [← Finset.mul_sum, sum_phase]
    by_cases h : bracket (first o) (second o) = 0 <;> simp [h, mul_comm]
  simpa using congrArg Complex.re h

theorem success_fourth (ψ : V n → ℂ) (hn : normalized ψ) :
    (2/5 : ℝ) * (1-fourth ψ) ≤ success ψ := by
  have h0 : scoreMoment ψ 0 = 1 := by
    simpa only [scoreMoment, law, zero_mul, AddChar.map_zero_eq_one,mul_one] using law_one ψ hn
  have hs := score_total ψ hn
  rw [show (univ : Finset K) = {0,1,2,3,4} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    h0, Complex.one_re] at hs
  linarith [scoreMoment_bound ψ hn 1 (by decide), scoreMoment_bound ψ hn 2 (by decide),
    scoreMoment_bound ψ hn 3 (by decide), scoreMoment_bound ψ hn 4 (by decide)]

#print axioms inversion
#print axioms success_fourth
end Five
