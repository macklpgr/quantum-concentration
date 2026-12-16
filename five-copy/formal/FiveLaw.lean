import FiveEnergy

/-! The two commuting moment labels read by the decoder. The distribution
here is the joint computational readout *before* the last, coherent step.
Only functions of the measured coset are used for acceptance. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

def bracket (u s : Point n) : K := pair u.2 s.1 - pair s.2 u.1

def labelS (c a : V n) : Point n := (c,-a)
def labelH (c r b : V n) : Point n := (-r-c,-b)

@[simp] theorem pair_neg (a b : V n) : pair (-a) b = -pair a b := by
  simpa only [zero_sub, zero_pair] using pair_sub 0 a b

@[simp] theorem pair_neg' (a b : V n) : pair a (-b) = -pair a b := by
  simpa only [zero_sub, pair_zero] using pair_sub' a 0 b

theorem read_score (c r a b : V n) :
    bracket (labelS c a) (labelH c r b) = score c r a b := by
  simp only [labelS,labelH,bracket,pair_neg,pair_sub',pair_neg',score]
  ring

abbrev Words (n : ℕ) := V n × V n × V n × V n × V n

def mass (ψ : V n → ℂ) (o : Words n) : ℝ :=
  let (c,r,z,b,a) := o
  ‖fourier phase ψ c r z a b‖^2 / ((5:ℝ)^n)^2

def first (o : Words n) : Point n := labelS o.1 o.2.2.2.2
def second (o : Words n) : Point n := labelH o.1 o.2.1 o.2.2.2.1

def law (ψ : V n → ℂ) (f : Point n → Point n → ℂ) : ℂ :=
  ∑ o : Words n, (mass ψ o : ℂ) * f (first o) (second o)

def success (ψ : V n → ℂ) : ℝ :=
  ∑ o : Words n, if bracket (first o) (second o) = 0 then 0 else mass ψ o

lemma fourier_as_ft (ψ : V n → ℂ) (c r z a b : V n) :
    fourier phase ψ c r z a b = ft (fun v => ft (fun u => raw ψ u v z r c) a) b := by
  unfold fourier ft
  simp only [AddChar.map_add_eq_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  ring

lemma double_cross (ψ : V n → ℂ) (c r z q s : V n) :
    (∑ b, ∑ a, phase (pair a q + pair b s) * (↑(‖fourier phase ψ c r z a b‖^2) : ℂ)) =
    ((5:ℂ)^n)^2 * ∑ v, ∑ u, raw ψ u v z r c * conj (raw ψ (u+q) (v+s) z r c) := by
  rw [sum_comm]
  have hb (a : V n) :
      (∑ b, phase (pair a q + pair b s) * (↑(‖fourier phase ψ c r z a b‖^2) : ℂ)) =
        5^n * ∑ v, phase (pair a q) *
          (ft (fun u => raw ψ u v z r c) a * conj (ft (fun u => raw ψ u (v+s) z r c) a)) := by
    simp only [normmul, fourier_as_ft, AddChar.map_add_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, ft_cross, ← Finset.mul_sum]
    ring
  simp_rw [hb]
  rw [← Finset.mul_sum, sum_comm]
  simp_rw [ft_cross]
  rw [← Finset.mul_sum]
  ring

def mixed (u v : Point n) (c r : V n) : K :=
  pair u.2 c + pair v.2 (-r-c)

theorem law_cross (ψ : V n → ℂ) (u v : Point n) :
    law ψ (fun S H => phase (bracket u S + bracket v H)) =
    ∑ c, ∑ r, ∑ z, ∑ y, ∑ x, phase (mixed u v c r) *
      (raw ψ x y z r c * conj (raw ψ (x+u.1) (y+v.1) z r c)) := by
  unfold law
  simp only [Words, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro z _
  let A := phase (mixed u v c r) / ((5:ℂ)^n)^2
  calc
    _ = A * ∑ b, ∑ a, phase (pair a u.1 + pair b v.1) *
        (↑(‖fourier phase ψ c r z a b‖^2) : ℂ) := by
      simp only [Finset.mul_sum]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      have h : bracket u (labelS c a) + bracket v (labelH c r b) =
          mixed u v c r + (pair a u.1 + pair b v.1) := by
        simp only [labelS,labelH,bracket,pair_neg,mixed]
        ring
      change (↑(‖fourier phase ψ c r z a b‖^2 / ((5:ℝ)^n)^2) : ℂ) *
        phase (bracket u (labelS c a) + bracket v (labelH c r b)) = _
      rw [h, AddChar.map_add_eq_mul, Complex.ofReal_div]
      push_cast
      unfold A
      ring
    _ = _ := by
      rw [double_cross, ← mul_assoc, div_mul_cancel₀ _ (by norm_num : ((5:ℂ)^n)^2 ≠ 0)]
      simp only [Finset.mul_sum]

#print axioms law_cross
end Five
