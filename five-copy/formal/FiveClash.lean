import FivePauli

/-! Large Pauli coefficients commute. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

lemma chord (t : K) (ht : t ≠ 0) : 1 ≤ ‖phase t - 1‖ := by
  have h := sum_phase t
  have h3 : (3:K)*t = -(t+t) := by linear_combination t * five_zero
  have h4 : (4:K)*t = -t := by linear_combination t * five_zero
  rw [if_neg ht, show (univ : Finset K) = {0,1,2,3,4} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    zero_mul, one_mul, AddChar.map_zero_eq_one, h3, h4, two_mul, ← phase_conj, ← phase_conj,
    AddChar.map_add_eq_mul] at h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re, Complex.conj_re,
    Complex.mul_re] at hr
  have hs := Complex.normSq_eq_norm_sq (phase t)
  rw [Complex.normSq_apply, phase_norm] at hs
  have hre : (phase t).re ≤ 1/2 := by nlinarith
  apply (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply, Complex.sub_re,Complex.sub_im,
    Complex.one_re, Complex.one_im]
  nlinarith

theorem expect_le_one (ψ : State n) (hn : normalized ψ) (u : Point n) : ‖expect ψ u‖ ≤ 1 := by
  have h := ov_bound ψ (weyl u ψ)
  rw [weyl_energy, show energy ψ=1 from hn, ← coeff, coeff_norm] at h
  linarith

lemma expectation_error (ψ : State n) (hn : normalized ψ) (u v : Point n)
    (hu : 2/3 < ‖expect ψ u‖^2) (hv : 2/3 < ‖expect ψ v‖^2) :
    ‖ov ψ (weyl u (weyl v ψ)) - coeff ψ u * coeff ψ v‖ < 1/3 := by
  have h := ov_bound (residual ψ (weyl (-u) ψ)) (residual ψ (weyl v ψ))
  rw [residual_ov _ _ _ hn, adjoint, residual_energy _ _ hn, residual_energy _ _ hn,
    weyl_energy, weyl_energy, show energy ψ=1 from hn, ← coeff, ← coeff, coeff_neg,
    starRingEnd_self_apply, Complex.norm_conj, coeff_norm, coeff_norm] at h
  linarith

theorem clash (ψ : State n) (hn : normalized ψ) (u v : Point n)
    (hu : 2/3 < ‖expect ψ u‖^2) (hv : 2/3 < ‖expect ψ v‖^2) : bracket u v = 0 := by
  by_contra hne
  let A := coeff ψ u * coeff ψ v
  let b := ov ψ (weyl v (weyl u ψ))
  let z := phase (bracket u v)
  have hl : (2:ℝ)/3 < ‖A‖ := by
    dsimp [A]
    rw [norm_mul, coeff_norm, coeff_norm]
    have h := mul_lt_mul_of_pos_left hu (show 0 < ‖expect ψ v‖ ^ 2 by linarith)
    nlinarith [mul_nonneg (norm_nonneg (expect ψ u)) (norm_nonneg (expect ψ v))]
  have h1 : ‖z*b - A‖ < 1/3 := by
    have e := expectation_error ψ hn u v hu hv
    rw [weyl_commute,ov_smul] at e
    exact e
  have h2 : ‖z*(b-A)‖ < 1/3 := by
    have e := expectation_error ψ hn v u hv hu
    rw [mul_comm (coeff ψ v)] at e
    rw [norm_mul, show ‖z‖=1 from phase_norm _, one_mul]
    exact e
  have heq : (z-1)*A = (z*b-A)-z*(b-A) := by ring
  have h3 : ‖(z-1)*A‖ < 2/3 := by
    rw [heq]
    apply lt_of_le_of_lt (norm_sub_le _ _)
    linarith
  rw [norm_mul] at h3
  have h4 : 1 ≤ ‖z-1‖ := chord _ hne
  nlinarith

#print axioms clash
end Five
