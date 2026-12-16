import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Module.Pi

/-!
The five-copy calculation in the computational basis.
Fourier transforms are unnormalised. The omitted common scalar in the two
partial transforms is 5^(-n), independent of every label and measurement.
-/

noncomputable section
namespace Five
open Finset
abbrev K := ZMod 5
abbrev V (n : ℕ) := Fin n → K
variable {n : ℕ}

theorem five_zero : (5:K) = 0 := by decide
theorem ten_zero : (10:K) = 0 := by decide

def pair (a u : V n) : K := ∑ i, a i * u i

@[simp] theorem pair_add (a b u : V n) :
    pair (a+b) u = pair a u + pair b u := by
  simp only [pair, Pi.add_apply, add_mul, sum_add_distrib]

@[simp] theorem pair_sub (a b u : V n) :
    pair (a-b) u = pair a u - pair b u := by
  simp only [pair, Pi.sub_apply, sub_mul, sum_sub_distrib]

@[simp] theorem pair_add' (a u v : V n) :
    pair a (u+v) = pair a u + pair a v := by
  simp only [pair, Pi.add_apply, mul_add, sum_add_distrib]

@[simp] theorem pair_sub' (a u v : V n) :
    pair a (u-v) = pair a u - pair a v := by
  simp only [pair, Pi.sub_apply, mul_sub, sum_sub_distrib]

@[simp] theorem pair_smul (s : K) (a u : V n) :
    pair (s • a) u = s * pair a u := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

@[simp] theorem pair_smul' (s : K) (a u : V n) :
    pair a (s • u) = s * pair a u := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- Copy amplitudes in Newton coordinates, with rows of Pascal's matrix. -/
def raw (ψ : V n → ℂ) (u v z r c : V n) : ℂ :=
  ψ u * ψ (u+v) * ψ (u+(2:K) • v+z) *
    ψ (u+(3:K) • v+(3:K) • z+r) * ψ (u+(4:K) • v+(6:K) • z+(4:K) • r+c)

theorem raw_cycle (ψ : V n → ℂ) (u v z r c : V n) :
    raw ψ (u+v) (v+z) (z+r) (r+c) c = raw ψ u v z r c := by
  have e2 : u+v+(v+z) = u+(2:K) • v+z := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e3 : u+v+(2:K) • (v+z)+(z+r) = u+(3:K) • v+(3:K) • z+r := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e4 : u+v+(3:K) • (v+z)+(3:K) • (z+r)+(r+c) =
      u+(4:K) • v+(6:K) • z+(4:K) • r+c := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e0 : u+v+(4:K) • (v+z)+(6:K) • (z+r)+(4:K) • (r+c)+c = u := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
    simp [five_zero, ten_zero]
  unfold raw
  rw [e0, e4, e3, e2]
  ring

def fourier (e : AddChar K ℂ) (ψ : V n → ℂ) (c r z a b : V n) : ℂ :=
  ∑ v : V n, ∑ u : V n, e (pair a u + pair b v) * raw ψ u v z r c

theorem fourier_cycle (e : AddChar K ℂ) (ψ : V n → ℂ) (c r z a b : V n) :
    fourier e ψ c (r+c) (z+r) a (b-a) =
      e (pair (b-a) z) * fourier e ψ c r z a b := by
  unfold fourier
  rw [← Equiv.sum_comp (Equiv.addRight z), Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  rw [← Equiv.sum_comp (Equiv.addRight v), Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  change e (pair a (u+v) + pair (b-a) (v+z)) * raw ψ (u+v) (v+z) (z+r) (r+c) c = _
  rw [raw_cycle, ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [pair_sub, pair_add']
  ring

#print axioms raw_cycle
#print axioms fourier_cycle
end Five
