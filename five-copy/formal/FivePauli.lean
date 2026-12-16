import FiveSuccess

/-! Ordered displacement operators, their symplectic commutator and correlations.
The factor 3 in K is the inverse of 2. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}
abbrev State (n : ℕ) := V n → ℂ

def weyl (u : Point n) (f : State n) : State n :=
  fun x => phase (pair u.2 x - 3*pair u.2 u.1) * f (x-u.1)

def ov (f g : State n) : ℂ := ∑ x, conj (f x) * g x
def energy (f : State n) : ℝ := ∑ x, ‖f x‖ ^ 2
def coeff (f : State n) (u : Point n) : ℂ := ov f (weyl u f)

@[simp] lemma bracket_same (u : Point n) : bracket u u = 0 := by simp [bracket]
lemma bracket_anti (u v : Point n) : bracket u v = -bracket v u := by
  unfold bracket; ring
@[simp] lemma bracket_right_zero (u : Point n) : bracket u 0 = 0 := by simp [bracket]
@[simp] lemma bracket_add (u v w : Point n) :
    bracket u (v+w) = bracket u v + bracket u w := by
  simp only [bracket,Prod.fst_add,Prod.snd_add,pair_add,pair_add']; ring
@[simp] lemma bracket_neg (u v : Point n) : bracket u (-v) = -bracket u v := by
  simp only [bracket,Prod.fst_neg,Prod.snd_neg,pair_neg,pair_neg']; ring

@[simp] theorem weyl_zero (f : State n) : weyl 0 f = f := by
  ext1 x
  simp [weyl]

theorem weyl_add (u v : Point n) (f : State n) (x : V n) :
    weyl u (weyl v f) x = phase (3*bracket u v) * weyl (u+v) f x := by
  simp only [weyl, Prod.fst_add, Prod.snd_add, ← sub_add_eq_sub_sub, ← mul_assoc,
    ← AddChar.map_add_eq_mul]
  congr 2
  simp only [pair_add,pair_add',pair_sub',bracket]
  linear_combination (pair v.2 u.1)*five_zero

theorem weyl_commute (u v : Point n) (f : State n) :
    weyl u (weyl v f) = phase (bracket u v) • weyl v (weyl u f) := by
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, weyl_add, ← mul_assoc, ← AddChar.map_add_eq_mul]
  rw [add_comm v u, bracket_anti v u]
  congr 2
  linear_combination (bracket u v) * five_zero

@[simp] lemma weyl_energy (u : Point n) (f : State n) :
    energy (weyl u f) = energy f := by
  simp only [energy, weyl, norm_mul, phase_norm, one_mul]
  exact Equiv.sum_comp (Equiv.subRight u.1) (fun x => ‖f x‖^2)

@[simp] theorem ov_self (f : State n) : ov f f = (energy f : ℂ) := by
  simp only [ov, energy, Complex.ofReal_sum, normmul]
  apply sum_congr rfl
  intro x _
  rw [mul_comm]

theorem ov_flip (f g : State n) : conj (ov f g) = ov g f := by
  simp only [ov, map_sum, map_mul,starRingEnd_self_apply]
  apply sum_congr rfl
  intro x _
  rw [mul_comm]

theorem ov_smul (f g : State n) (z : ℂ) : ov f (z • g) = z * ov f g := by
  simp only [ov, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  ring

theorem ov_weyl (f g : State n) (u : Point n) : ov (weyl u f) (weyl u g) = ov f g := by
  unfold ov
  apply Fintype.sum_equiv (Equiv.subRight u.1)
  intro x
  simp only [weyl, map_mul, phase_conj]
  rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, neg_add_cancel, phase.map_zero_eq_one, one_mul]
  rfl

theorem adjoint (f g : State n) (u : Point n) : ov (weyl (-u) f) g = ov f (weyl u g) := by
  have hu : weyl u (weyl (-u) f) = f := by
    funext x
    rw [weyl_add]
    simp
  rw [← ov_weyl (weyl (-u) f) g u, hu]

theorem coeff_neg (f : State n) (u : Point n) : coeff f (-u) = conj (coeff f u) := by
  unfold coeff
  rw [← adjoint, ov_flip, neg_neg]

theorem coeff_eq (f : State n) (u : Point n) :
    coeff f u = phase (3*pair u.2 u.1) * expect f u := by
  unfold coeff ov expect
  rw [← Equiv.sum_comp (Equiv.addRight u.1), Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  have h : pair u.2 (x+u.1) - 3*pair u.2 u.1 = 3*pair u.2 u.1 + pair u.2 x := by
    rw [pair_add']
    linear_combination -(pair u.2 u.1)*five_zero
  simp only [Equiv.coe_addRight, weyl, add_sub_cancel_right, h, AddChar.map_add_eq_mul]
  ring

@[simp] theorem coeff_norm (f : State n) (u : Point n) :
    ‖coeff f u‖ = ‖expect f u‖ := by rw [coeff_eq, norm_mul, phase_norm, one_mul]

theorem ov_bound (f g : State n) : 2*‖ov f g‖ ≤ energy f + energy g := by
  unfold ov energy
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

def residual (f g : State n) : State n := g - ov f g • f

theorem residual_ov (f g h : State n) (hf : normalized f) :
    ov (residual f g) (residual f h) = ov g h - conj (ov f g) * ov f h := by
  have hh : ov f f = 1 := by rw [ov_self, show energy f=1 from hf, Complex.ofReal_one]
  have form : ov (residual f g) (residual f h) =
      ov g h - ov g f * ov f h - conj (ov f g)*ov f h +
        conj (ov f g)*ov f h*ov f f := by
    simp only [residual, ov, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      map_sub, map_mul]
    -- Collapse only the outer correlations.
    let a := ∑ x, conj (f x) * g x
    let b := ∑ x, conj (f x) * h x
    change (∑ x, (conj (g x)-conj a*conj (f x))*(h x - b*f x)) =
       (∑ x, conj (g x)*h x) - (∑ x, conj (g x)*f x)*b - conj a*b +
       conj a*b*(∑ x, conj (f x)*f x)
    rw [Finset.sum_mul, show conj a * b = ∑ x, conj a * (conj (f x) * h x) from
      Finset.mul_sum _ _ _]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    conv_rhs => arg 2; arg 1; rw [← Finset.mul_sum]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [form, hh, ← ov_flip f g]
  ring

theorem residual_energy (f g : State n) (hf : normalized f) :
    energy (residual f g) = energy g - ‖ov f g‖^2 := by
  apply Complex.ofReal_injective
  rw [← ov_self, residual_ov _ _ _ hf, ov_self, Complex.ofReal_sub, normmul, mul_comm]

#print axioms weyl_commute
#print axioms residual_energy
end Five
