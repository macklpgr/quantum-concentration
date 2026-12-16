import FiveChar

/-! Orthogonality of Fourier shifts and the Pauli second moment. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

def ft (f : V n → ℂ) (u : V n) := ∑ x, phase (pair u x) * f x

lemma ortho (d x : V n) (g : V n → ℂ) :
    (∑ y, (∑ a, phase (pair a d + pair a x - pair a y)) * g y) =
       5^n * g (x+d) := by
  have aux (y : V n) : (∑ a, phase (pair a d + pair a x - pair a y)) =
      if x+d=y then ((5:ℂ)^n) else 0 := by
    simp_rw [← pair_add', ← pair_sub']
    simp only [sum_pair, sub_eq_zero, add_comm d x]
  simp_rw [aux, ite_mul, zero_mul]
  rw [Fintype.sum_ite_eq]

lemma ft_cross (f g : V n → ℂ) (d : V n) :
    ∑ a, phase (pair a d) * (ft f a * conj (ft g a)) =
      5^n * ∑ x, f x * conj (g (x+d)) := by
  simp only [ft, map_sum, map_mul, phase_conj, Fintype.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  conv_rhs => rw [← mul_assoc, mul_comm (5^n : ℂ), mul_assoc]
  rw [← ortho d x (fun y => conj (g y))]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  ring

abbrev Point (n : ℕ) := V n × V n

/-- Ordered Pauli displacement expectation. The midpoint phase has modulus one
and cancels in the joint syndrome characteristic function. -/
def expect (ψ : V n → ℂ) (u : Point n) : ℂ :=
  ∑ x, phase (pair u.2 x) * (ψ x * conj (ψ (x+u.1)))

def normalized (ψ : V n → ℂ) : Prop := ∑ x, ‖ψ x‖^2 = 1

theorem second_moment (ψ : V n → ℂ) (h : normalized ψ) :
    ∑ u, ‖expect ψ u‖^2 = (5:ℝ)^n := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_pow, Fintype.sum_prod_type]
  have hp : (∑ x, (↑(‖ψ x‖^2) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, show ∑ x, ‖ψ x‖^2 = 1 from h, Complex.ofReal_one]
  have hq (q : V n) : ∑ p, (↑(‖expect ψ (q,p)‖^2) : ℂ) =
      (5:ℂ)^n * ∑ x, (↑(‖ψ x‖^2):ℂ)*(↑(‖ψ (x+q)‖^2):ℂ) := by
    simp_rw [normmul]
    have hc := ft_cross (fun x => ψ x * conj (ψ (x+q))) (fun x => ψ x * conj (ψ (x+q))) 0
    simp only [pair_zero, AddChar.map_zero_eq_one, one_mul, add_zero] at hc
    change ∑ p, ft (fun x => ψ x * conj (ψ (x+q))) p *
      conj (ft (fun x => ψ x * conj (ψ (x+q))) p) = _
    rw [hc]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [map_mul, starRingEnd_self_apply]
    ring
  simp_rw [hq]
  rw [← Finset.mul_sum, sum_comm]
  have he (x : V n) : ∑ q, (↑(‖ψ (x+q)‖^2) : ℂ) = 1 := by
    exact (Equiv.sum_comp (Equiv.addLeft x) (fun y => (↑(‖ψ y‖^2) : ℂ))).trans hp
  simp_rw [← Finset.mul_sum, he, mul_one, hp]
  norm_num

#print axioms second_moment
end Five
