import Std

/-!
First slope argument in the cubic words proof.

The outer index of a coefficient is 2*s or 2*s+1. Scale all valuations
by j; m here denotes j*(p-1)/3. Assume the parity estimates, the three
bounds for the grouped Fourier sum and a hypothetical slope a < j/2.
Then the only multiset that can have the cost of the all-ones term or
less is the all-ones multiset itself. The exact Fourier valuation of
that term is established by interpolation in the paper.
-/
namespace Slope

structure Jet where
  s : Int
  odd : Bool
  v : Int

def degree (x : Jet) : Int := 2*x.s + if x.odd then 1 else 0

def Parity (j a : Int) (x : Jet) : Prop :=
  0 ≤ x.s ∧ x.s*j + (if x.odd then a else 0) ≤ x.v

def D (xs : List Jet) : Int := (xs.map degree).sum
def V (xs : List Jet) : Int := (xs.map Jet.v).sum

variable {j a m p : Int} {xs : List Jet}

/-- The deficit relative to the half-degree bound is at most j-2a
in doubled valuations per factor, strictly less at even indices. -/
theorem parity_cost (ha : 0 ≤ a) (h : 2*a < j)
    (ok : ∀ x ∈ xs, Parity j a x) :
    0 ≤ V xs ∧
    D xs*j - (xs.length : Int)*(j-2*a) ≤ 2*V xs ∧
    (2*V xs = D xs*j - (xs.length : Int)*(j-2*a) →
       ∀ x ∈ xs, x.odd = true) := by
  induction xs with
  | nil => simp [D, V]
  | cons x xs ih =>
    obtain ⟨nn, low, eq⟩ := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    obtain ⟨s, val⟩ := ok x (by simp)
    have nonneg := Int.mul_nonneg s (show 0 ≤ j by omega)
    have one : 0 ≤ x.v ∧ degree x*j - (j-2*a) ≤ 2*x.v ∧
        (2*x.v = degree x*j - (j-2*a) → x.odd = true) := by
      cases b : x.odd <;>
        simp only [degree, b, Bool.false_eq_true, ↓reduceIte,
          Int.add_mul, Int.mul_assoc, Int.zero_mul, Int.one_mul, implies_true, and_true] at val ⊢ <;> omega
    simp only [D, V] at nn low eq ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
               Int.natCast_one, Int.add_mul, Int.one_mul]
    refine ⟨by omega, by omega, ?_⟩
    intro tight y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact one.2.2 (by omega)
    · exact eq (by omega) y mem

theorem all_ones (ok : ∀ x ∈ xs, Parity j a x)
    (odd : ∀ x ∈ xs, x.odd = true) :
    (xs.length : Int) ≤ D xs ∧
    ((xs.length : Int) = D xs → ∀ x ∈ xs, degree x = 1) := by
  induction xs with
  | nil => simp [D]
  | cons x xs ih =>
    obtain ⟨low, eq⟩ := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
                            (fun y hy => odd y (List.mem_cons_of_mem _ hy))
    have sx := (ok x (by simp)).1
    have b := odd x (by simp)
    have dx : 1 ≤ degree x := by simp [degree, b]; omega
    simp only [D] at low eq ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons,
        Int.natCast_add, Int.natCast_one]
    refine ⟨by omega, ?_⟩
    intro tight y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · omega
    · exact eq (by omega) y mem

/-- Fourier valuation hypotheses for the multiset of indices. The
grouped term is taken in character 1 modulo p-1. -/
structure Group (p j m f : Int) (xs : List Jet) : Prop where
  size : (xs.length : Int) = p
  character : (p-1) ∣ D xs - 1
  integral : 0 ≤ f
  first : D xs = 1 → 4*m-j ≤ f
  middle : D xs = p → m-j ≤ f

theorem nonneg_degree (ok : ∀ x ∈ xs, Parity j a x) : 0 ≤ D xs := by
  induction xs with
  | nil => simp [D]
  | cons x xs ih =>
    have t := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    have sx := (ok x (by simp)).1
    have d : 0 ≤ degree x := by unfold degree; split <;> omega
    unfold D at t ⊢
    simp only [List.map_cons, List.sum_cons]
    omega

theorem degree_range {d : Int} (hp : 7 ≤ p) (hd : 0 ≤ d) (h : (p-1) ∣ d-1) :
    d = 1 ∨ d = p ∨ 2*p-1 ≤ d := by
  obtain ⟨n, hn⟩ := h
  have pm : 0 ≤ p-1 := by omega
  by_cases neg : n ≤ -1
  · have f := Int.mul_le_mul_of_nonneg_left neg pm
    rw [Int.mul_neg_one] at f
    omega
  by_cases small : n ≤ 1
  · have z : n = 0 ∨ n = 1 := by omega
    rcases z with rfl | rfl <;> simp at hn <;> omega
  have f := Int.mul_le_mul_of_nonneg_left (show 2 ≤ n by omega) pm
  omega

theorem first_isolation {f : Int} (hp : 7 ≤ p) (hm : (p-1)*j = 3*m)
    (ha : 0 ≤ a) (h : 2*a < j) (ok : ∀ x ∈ xs, Parity j a x)
    (g : Group p j m f xs) (cheap : V xs + f ≤ p*a+m-j) :
    D xs = p ∧ f = m-j ∧ V xs = p*a ∧ ∀ x ∈ xs, degree x = 1 := by
  have jp : 0 < j := by omega
  have h₁ := Int.mul_le_mul_of_nonneg_right (show 6 ≤ p-1 by omega)
    (show 0 ≤ j by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left (show 2*a ≤ j by omega)
    (show 0 ≤ p by omega)
  rw [Int.mul_left_comm] at h₂
  obtain ⟨nn, low, eq⟩ := parity_cost ha h ok
  rw [g.size, Int.mul_sub, Int.mul_left_comm p 2 a] at low eq
  have ident : p*j-j = 3*m := by rw [Int.sub_mul, Int.one_mul] at hm; exact hm
  rcases degree_range hp (nonneg_degree ok) g.character with one | exactP | large
  · have l := g.first one
    omega
  · have b := g.middle exactP
    rw [exactP] at low eq
    have tight := eq (by omega)
    exact ⟨exactP, by omega, by omega, (all_ones ok tight).2 (g.size.trans exactP.symm)⟩
  · have big := Int.mul_le_mul_of_nonneg_right large (show 0 ≤ j by omega)
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc] at big
    have f0 := g.integral
    omega

#print axioms parity_cost
#print axioms first_isolation

end Slope
