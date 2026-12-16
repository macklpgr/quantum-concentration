import FiveModes

/-! Weyl coefficients are bounded by cyclic autocorrelations of the
component norms of a noncommuting measurement. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

lemma ov_cs (f g : State n) : ‖ov f g‖ ≤ Real.sqrt (energy f) * Real.sqrt (energy g) := by
  have h := norm_sum_le univ (fun i => conj (f i) * g i)
  simp only [norm_mul,Complex.norm_conj] at h
  apply le_trans h
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow, Real.sq_sqrt (energy_nonneg f),Real.sq_sqrt (energy_nonneg g)]
  exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => ‖f i‖) (fun i => ‖g i‖)

lemma mode_shift (ψ : State n) (v w : Point n) (a : K) :
    weyl v (weyl w (mode ψ v a)) =
      phase (a + bracket v w) • weyl w (mode ψ v a) := by
  rw [weyl_commute,mode_eigen_one,weyl_scale,smul_smul,← AddChar.map_add_eq_mul,add_comm]

lemma shift_overlap (ψ : State n) (v w : Point n) (a : K) :
    ov ψ (weyl w (mode ψ v a)) =
    ov (mode ψ v (a + bracket v w)) (weyl w (mode ψ v a)) := by
  conv_lhs => arg 1; rw [← mode_sum ψ v]
  rw [← ov_flip, ov_sum, Finset.sum_eq_single (a + bracket v w),ov_flip]
  · intro b _ hb
    exact orthogonal_modes v (mode_shift _ _ _ _) (mode_eigen_one _ _ _) (Ne.symm hb)
  · simp

lemma correlation (ψ : State n) (v w : Point n) :
    ‖expect ψ w‖ ≤ ∑ a, Real.sqrt (massMode ψ v a) *
      Real.sqrt (massMode ψ v (a + bracket v w)) := by
  rw [← coeff_norm,coeff]
  conv_lhs => arg 1; arg 2; arg 2; rw [← mode_sum ψ v]
  rw [weyl_sum,ov_sum]
  apply le_trans (norm_sum_le _ _)
  apply sum_le_sum
  intro a _
  rw [shift_overlap]
  apply le_trans (ov_cs _ _)
  rw [weyl_energy, mul_comm]
  exact le_rfl

def roots (ψ : State n) (v : Point n) (j d i : K) : ℝ :=
  Real.sqrt (massMode ψ v (j+i*d))

lemma scale_correlation (ψ : State n) (v w : Point n) (h : bracket v w ≠ 0)
    (j k : K) :
    ‖expect ψ (k • w)‖ ≤
    ∑ i, roots ψ v j (bracket v w) i * roots ψ v j (bracket v w) (i+k) := by
  have he := correlation ψ v (k • w)
  rw [bracket_smul',← Equiv.sum_comp (Equiv.addLeft j),
    ← Equiv.sum_comp (Equiv.mulRight₀ (bracket v w) h)] at he
  simpa only [Equiv.coe_addLeft, Equiv.coe_mulRight,roots,add_mul,add_assoc] using he

lemma roots_profile (ψ : State n) (hn : normalized ψ) (v : Point n)
    (j d : K) (hd : d ≠ 0) (hj : ∀ i, massMode ψ v i ≤ massMode ψ v j) :
    (∀ i, 0 ≤ roots ψ v j d i) ∧
    (∀ i, roots ψ v j d i ^ 2 ≤ roots ψ v j d 0 ^ 2) ∧
    (∑ i, roots ψ v j d i ^ 2) = 1 ∧
    5 * (∑ i, (roots ψ v j d i ^ 2)^2) = 1 + 4 * pairMean ψ v := by
  have eq (i : K) : roots ψ v j d i ^ 2 = massMode ψ v (j+i*d) :=
    Real.sq_sqrt (energy_nonneg _)
  refine ⟨fun _ => Real.sqrt_nonneg _,?_,?_,?_⟩
  · intro i
    rw [eq,eq,zero_mul,add_zero]
    exact hj _
  · have h := mode_total ψ hn v
    rw [← Equiv.sum_comp (Equiv.addLeft j), ← Equiv.sum_comp (Equiv.mulRight₀ d hd)] at h
    simpa only [Equiv.coe_addLeft,Equiv.coe_mulRight,eq] using h
  · have h := mode_collision ψ hn v
    rw [← Equiv.sum_comp (Equiv.addLeft j), ← Equiv.sum_comp (Equiv.mulRight₀ d hd)] at h
    simpa only [Equiv.coe_addLeft,Equiv.coe_mulRight,eq] using h

#print axioms scale_correlation
#print axioms roots_profile
end Five
