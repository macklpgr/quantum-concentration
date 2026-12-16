import FivePlane

/-! Self-duality of squared Weyl expectations and the commuting mass. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

lemma self_dual (ψ : State n) (v : Point n) :
    ∑ u, phase (bracket u v) * (↑(‖expect ψ u‖^2) : ℂ) =
      (5:ℂ)^n * (↑(‖expect ψ v‖^2) : ℂ) := by
  simp_rw [normmul]
  let f (q x : V n) := ψ x * conj (ψ (x+q))
  rw [Fintype.sum_prod_type]
  have h (q : V n) :
      ∑ p : V n, phase (bracket (q,p) v) * (expect ψ (q,p) * conj (expect ψ (q,p))) =
        5^n * ∑ x, phase (-pair v.2 q) * (f q x * conj (f q (x+v.1))) := by
    change ∑ p : V n, phase (pair p v.1 - pair v.2 q) *
      (ft (f q) p * conj (ft (f q) p)) = _
    simp only [sub_eq_add_neg,add_comm (pair _ v.1),AddChar.map_add_eq_mul,mul_assoc,
      ← Finset.mul_sum]
    rw [ft_cross]
    ring
  simp_rw [h]
  rw [← Finset.mul_sum,sum_comm]
  unfold expect
  rw [map_sum, Finset.sum_mul_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft x)]
  apply sum_congr rfl
  intro q _
  simp only [f,Equiv.coe_addLeft, map_mul,starRingEnd_self_apply,phase_conj,pair_add',
    add_right_comm x v.1 q,AddChar.map_add_eq_mul]
  have he : phase (pair v.2 x) * phase (-pair v.2 x) = 1 := by
    rw [← AddChar.map_add_eq_mul,add_neg_cancel, AddChar.map_zero_eq_one]
  linear_combination -(phase (-pair v.2 q) * ψ x * conj (ψ (x+q)) *
    conj (ψ (x+v.1)) * ψ (x+q+v.1)) * he

def pairMean (ψ : State n) (v : Point n) : ℝ :=
  (‖expect ψ v‖^2 + ‖expect ψ ((2:K) • v)‖^2)/2

lemma expect_neg (ψ : State n) (v : Point n) :
    ‖expect ψ (-v)‖ = ‖expect ψ v‖ := by
  rw [← coeff_norm,coeff_neg, Complex.norm_conj,coeff_norm]

lemma expect_zero (ψ : State n) (hn : normalized ψ) : ‖expect ψ 0‖ = 1 := by
  rw [← coeff_norm, coeff, weyl_zero, ov_self, show energy ψ = 1 from hn]
  norm_num

lemma moment_powers (ψ : State n) (hn : normalized ψ) (v : Point n) :
    ∑ j : K, ‖expect ψ (j • v)‖^2 = 1 + 4 * pairMean ψ v := by
  rw [five_sum, zero_smul, one_smul, expect_zero ψ hn,
    show (3:K) = -(2:K) by decide, show (4:K) = -1 by decide,
    neg_smul, neg_smul, one_smul, expect_neg, expect_neg]
  unfold pairMean
  ring

lemma commute_mass (ψ : State n) (hn : normalized ψ) (v : Point n) :
    5 * (∑ u, if bracket u v = 0 then ‖expect ψ u‖^2 else 0) =
    (5:ℝ)^n * (1 + 4 * pairMean ψ v) := by
  rw [← moment_powers ψ hn v]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sum,Complex.ofReal_sum,Complex.ofReal_ofNat]
  conv_rhs => rw [Finset.mul_sum]; simp only [← self_dual,bracket_smul']; rw [sum_comm]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  rw [← Finset.sum_mul,sum_phase]
  split <;> simp

lemma weighted_mass (ψ : State n) (hn : normalized ψ) (v : Point n) :
    5 * (∑ u, symWeight u v * ‖expect ψ u‖^2) =
      4 * (5:ℝ)^n * (2 + 3 * pairMean ψ v) := by
  have eq (u : Point n) : symWeight u v * ‖expect ψ u‖^2 =
      ‖expect ψ u‖^2 + 3 * (if bracket u v = 0 then ‖expect ψ u‖^2 else 0) := by
    unfold symWeight
    split <;> ring
  simp_rw [eq]
  rw [Finset.sum_add_distrib, second_moment ψ hn,← Finset.mul_sum]
  linarith [commute_mass ψ hn v]

theorem pair_estimate (ψ : State n) (hn : normalized ψ) :
    5 * (5:ℝ)^n * (scoreMoment ψ 1).re ≤
      ∑ v, (2 + 3 * pairMean ψ v) * ‖expect ψ v‖^3 := by
  have h := mul_le_mul_of_nonneg_left (weighted_bound ψ) (by norm_num : (0:ℝ) ≤ 5)
  conv_rhs at h =>
    rw [Finset.mul_sum]
    simp only [← mul_assoc,weighted_mass ψ hn]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(5:ℝ)^n)
  conv_rhs => rw [Finset.mul_sum]; simp only [← mul_assoc]
  convert h using 1
  ring

#print axioms self_dual
#print axioms pair_estimate
end Five
