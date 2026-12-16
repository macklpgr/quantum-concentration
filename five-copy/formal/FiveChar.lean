import FiveDecoder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The concrete character and finite Fourier identities used in the success calculation. -/
noncomputable section
open scoped ComplexConjugate Real
open Finset
namespace Five
instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

def omega : ℂ := Complex.exp (↑(2 * Real.pi / 5 : ℝ) * Complex.I)

lemma omega_fifth : omega ^ 5 = 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  push_cast
  convert Complex.exp_two_pi_mul_I using 2
  ring

def phase : AddChar K ℂ where
  toFun x := omega ^ x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [ZMod.val_add, ← pow_add]
    have h (m : ℕ) : omega^m = omega^(m%5) := by
      calc omega^m = omega^(m%5+5*(m/5)) := by rw [Nat.mod_add_div]
           _ = _ := by rw [pow_add, pow_mul, omega_fifth, one_pow, mul_one]
    exact (h _).symm

lemma phase_one : phase 1 ≠ 1 := by
  have hsin : 0 < Real.sin (2*Real.pi/5) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  change omega ^ (1:K).val ≠ (1:ℂ)
  rw [show (1:K).val = 1 from rfl, pow_one]
  intro h
  have eq := congrArg Complex.im h
  rw [omega, Complex.exp_ofReal_mul_I_im, Complex.one_im] at eq
  exact ne_of_gt hsin eq

@[simp] theorem phase_norm (a : K) : ‖phase a‖ = 1 := by
  change ‖omega ^ a.val‖ = 1
  rw [norm_pow, omega, Complex.norm_exp_ofReal_mul_I, one_pow]

@[simp] theorem phase_conj (a : K) : conj (phase a) = phase (-a) := by
  apply mul_left_cancel₀ (a:=phase a)
  · exact norm_pos_iff.mp (by rw [phase_norm]; norm_num)
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm]
  norm_num

variable {n : ℕ}
lemma char_orthogonal {G : Type} [AddCommGroup G] [Fintype G]
    (f : G → K) (h : ∀ x y, f (x+y) = f x + f y) (a : G) (ha : f a = 1) :
    ∑ x, phase (f x) = 0 := by
  by_contra h0
  apply phase_one
  apply mul_right_cancel₀ h0
  rw [Finset.mul_sum, one_mul, ← Equiv.sum_comp (Equiv.addLeft a) (fun x => phase (f x))]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.coe_addLeft, h, ha, AddChar.map_add_eq_mul]

theorem sum_phase (u : K) :
    ∑ x : K, phase (x*u) = if u=0 then 5 else 0 := by
  by_cases hu : u = 0
  · simp [hu, K, ZMod.card]
  rw [if_neg hu]
  exact char_orthogonal (fun x => x*u) (fun x y => add_mul x y u) (u⁻¹) (inv_mul_cancel₀ hu)

theorem sum_pair (u : V n) :
    ∑ x : V n, phase (pair x u) = if u=0 then ((5:ℂ)^n) else 0 := by
  by_cases hu : u=0
  · simp [hu, pair, V, K, ZMod.card]
  rw [if_neg hu]
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  apply char_orthogonal (fun x => pair x u) (fun x y => pair_add x y u)
    (fun j => if j=i then (u i)⁻¹ else 0)
  simp [pair, ite_mul, inv_mul_cancel₀ hi]

theorem pair_swap (u v : V n) : pair u v = pair v u := by
  unfold pair
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

@[simp] lemma pair_zero (u : V n) : pair u 0 = 0 := by simp [pair]
@[simp] lemma zero_pair (u : V n) : pair 0 u = 0 := by simp [pair]

theorem normmul (z : ℂ) : (↑(‖z‖^2) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

#print axioms phase_one
#print axioms phase_conj
#print axioms sum_pair
end Five
