import FiveDistance

/-! Relating the coherent output branches to the test statistic.
Coset representatives are chosen uniformly on the measured line. Their
redundancy factor is five. The two partial Fourier transforms and the final
Pauli projection give the other factors in the probability denominator. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

lemma parseval5 (g : K → ℂ) :
    (∑ j, ‖∑ s, phase (j*s)*g s‖^2) = 5 * ∑ s, ‖g s‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,normmul,map_sum,map_mul,phase_conj,
    Finset.sum_mul_sum]
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  have he (u : K) : (∑ j, phase (j*s) * g s * (phase (-(j*u))*conj (g u))) =
      (if s=u then (5:ℂ) else 0) * (g s * conj (g u)) := by
    have hd := sum_phase (s-u)
    simp only [sub_eq_zero] at hd
    rw [← hd, Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  simp_rw [he, ite_mul, zero_mul]
  simp

lemma corrected_norm (ψ : State n) (c r a b : V n) (j t : K) (w : V n) :
    ‖corrected phase ψ c r a b j t w‖ = ‖projected phase ψ c r a b j t w‖ := by
  unfold corrected
  simp only [norm_mul,phase_norm, one_mul]
  rw [projected_closed,projected_closed phase ψ c r a b j t w]
  simp

lemma corrected_sum (ψ : State n) (c r a b : V n) (t : K) (w : V n) :
    (∑ j, ‖corrected phase ψ c r a b j t w‖^2) =
      5 * ∑ s : K, ‖fourier phase ψ c (r+t • c) (w+s • c+t • r) a (b-t • a)‖^2 := by
  let g (s : K) := phase (s * pair a w + 3*s^2 * pair a c) *
    gauged phase ψ c r a b t (w + s • c)
  have he (j : K) : projected phase ψ c r a b j t w = ∑ s, phase (j*s)*g s := by
    apply sum_congr rfl
    intro s _
    simp only [g, ← mul_assoc, ← AddChar.map_add_eq_mul, add_assoc]
  simp_rw [corrected_norm,he]
  rw [parseval5]
  simp only [g, gauged,norm_mul,phase_norm,one_mul]

def shiftWords (s t : K) : Words n ≃ Words n where
  toFun := fun (c,r,w,b,a) => (c,r+t • c,w+s • c+t • r,b-t • a,a)
  invFun := fun (c,r,z,b,a) => (c,r-t • c,z-t • (r-t • c)-s • c,b+t • a,a)
  left_inv := by rintro ⟨c,r,w,b,a⟩; simp
  right_inv := by rintro ⟨c,r,z,b,a⟩; simp

def acceptedMass (ψ : State n) (o : Words n) : ℝ :=
  if bracket (first o) (second o) = 0 then 0 else mass ψ o

def output (ψ : State n) (o : Words n) (j t : K) : ℂ :=
  let (c,r,w,b,a) := o
  if score c r a b = 0 then 0 else corrected phase ψ c r a b j t w

def outputMass (ψ : State n) (o : Words n) (j t : K) : ℝ :=
  ‖output ψ o j t‖^2 / (125 * ((5:ℝ)^n)^2)

lemma output_total (ψ : State n) (o : Words n) (t : K) :
    (∑ j, outputMass ψ o j t) =
    (∑ s : K, acceptedMass ψ (shiftWords s t o)) / 25 := by
  rcases o with ⟨c,r,w,b,a⟩
  simp only [outputMass,output,acceptedMass, shiftWords, Equiv.coe_fn_mk,first,second,
    read_score,score_independent,mass]
  by_cases hs : score c r a b = 0
  · simp [hs]
  simp only [hs, if_false, ← Finset.sum_div,corrected_sum]
  ring

lemma output_probability (ψ : State n) :
    (∑ o, ∑ j, ∑ t, outputMass ψ o j t) = success ψ := by
  conv_lhs => enter [2, o]; rw [sum_comm]
  simp_rw [output_total, ← Finset.sum_div]
  rw [sum_comm]
  have hs (t : K) : (∑ o : Words n, ∑ s : K, acceptedMass ψ (shiftWords s t o)) =
      5 * success ψ := by
    rw [sum_comm]
    simp_rw [fun s => Equiv.sum_comp (shiftWords (n := n) s t) (acceptedMass ψ)]
    change (∑ _s : K, success ψ) = _
    simp [K, ZMod.card]
  simp_rw [hs]
  simp [K, ZMod.card]
  ring

theorem output_vector (ψ : State n) (o : Words n) (j t : K) :
    output ψ o j t = phase (t^3) * output ψ o j 0 := by
  rcases o with ⟨c,r,w,b,a⟩
  by_cases hs : score c r a b = 0
  · simp [output, hs]
  simp only [output, hs, if_false, exactOutput phase ψ c r a b hs, zero_pow (by decide : 3 ≠ 0),
    AddChar.map_zero_eq_one, one_mul]

#print axioms corrected_sum
#print axioms output_total
#print axioms output_probability
#print axioms output_vector
end Five
