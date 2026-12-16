import FiveReject

/-! The raw transform preserves inner products of tensor powers, with the
known Fourier normalization. This allows an upper bound against *every*
stabilizer and so against the supremum. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

def power5 (f : State n) (o : Words n) : ℂ :=
  let (x₀,x₁,x₂,x₃,x₄) := o
  f x₀ * (f x₁ * (f x₂ * (f x₃ * f x₄)))

def image5 (f : State n) (o : Words n) : ℂ :=
  let (c,r,z,b,a) := o
  fourier phase f c r z a b

lemma power_cross (f g : State n) :
    ∑ o, power5 f o * conj (power5 g o) = ov g f ^ 5 := by
  simp only [Words, Fintype.sum_prod_type, power5, ov]
  rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
  simp only [Finset.sum_mul,Finset.mul_sum,map_mul]
  refine sum_congr rfl (fun x _ => ?_)
  refine sum_congr rfl (fun y _ => ?_)
  refine sum_congr rfl (fun z _ => ?_)
  refine sum_congr rfl (fun w _ => ?_)
  refine sum_congr rfl (fun v _ => ?_)
  ring

lemma cross_flat (f g : State n) (c r z : V n) :
    (∑ b, ∑ a, fourier phase f c r z a b * conj (fourier phase g c r z a b)) =
     ((5:ℂ)^n)^2 * ∑ y, ∑ x, raw f x y z r c * conj (raw g x y z r c) := by
  have flat (h k : State n) :
      ∑ a, ft h a * conj (ft k a) = (5:ℂ)^n * ∑ x, h x * conj (k x) := by
    simpa only [pair_zero, AddChar.map_zero_eq_one,one_mul,add_zero] using ft_cross h k 0
  rw [sum_comm]
  simp_rw [fourier_as_ft,flat, ← Finset.mul_sum]
  rw [sum_comm]
  simp_rw [flat, ← Finset.mul_sum]
  rw [← mul_assoc, ← pow_two]

theorem image_cross (f g : State n) :
    ∑ o, image5 f o * conj (image5 g o) = ((5:ℂ)^n)^2 * ov g f ^ 5 := by
  have hs : ∑ o, power5 f (pascal o) * conj (power5 g (pascal o)) =
      ∑ o, power5 f o * conj (power5 g o) := Equiv.sum_comp (Equiv.ofBijective pascal
    (Finite.injective_iff_bijective.mp pascal_injective)) (fun o => power5 f o * conj (power5 g o))
  rw [← power_cross, ← hs]
  simp only [Words,Fintype.sum_prod_type,image5]
  simp_rw [cross_flat,← Finset.mul_sum]
  simp only [power5,pascal,raw,mul_assoc]

lemma image_energy (f : State n) :
    (∑ o, ‖image5 f o‖^2) = ((5:ℝ)^n)^2 * energy f ^ 5 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,normmul,image_cross,ov_self]
  push_cast
  rfl

#print axioms image_cross
end Five
