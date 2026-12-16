import FiveBase

/-!
A pointwise factorisation at the output of the cyclic decoder.  This version
writes the last Pauli measurement as a sum of controlled powers, so no basis of
eigenvectors or covariance of an arbitrary postselection is assumed.
-/
noncomputable section
namespace Five
open Finset
variable {n : ℕ}

def score (c r a b : V n) : K := pair a r + pair a c + pair b c
def slope (c r a b : V n) : K := pair (b-a) (r-c)

theorem score_independent (c r a b : V n) (t : K) :
    score c (r + t • c) a (b - t • a) = score c r a b := by
  simp only [score, pair_add', pair_smul', pair_sub, pair_smul]
  ring

def gauged (e : AddChar K ℂ) (ψ : V n → ℂ) (c r a b : V n) (t : K) (w : V n) : ℂ :=
  e (-t * pair (b-a) w) * fourier e ψ c (r + t • c) (w + t • r) a (b - t • a)

def shiftPhase (c r a b : V n) (t : K) : K :=
  -score c r a b * t^2 + slope c r a b * t

theorem step_exp (c r a b w : V n) (t : K) :
    -(t+1) * pair (b-a) (w + t • c) + pair (b - t • a - a) (w + t • r)
    = shiftPhase c r a b t + (-t * pair a w - 3*t^2 * pair a c) + -t * pair (b-a) w := by
  simp only [shiftPhase, score, slope, pair_add', pair_sub', pair_sub, pair_smul, pair_smul']
  linear_combination (t^2 * pair a c) * five_zero

theorem gauged_step (e : AddChar K ℂ) (ψ : V n → ℂ) (c r a b w : V n) (t : K) :
    gauged e ψ c r a b (t+1) (w + t • c) =
    e (shiftPhase c r a b t + (-t * pair a w - 3*t^2 * pair a c)) *
      gauged e ψ c r a b t w := by
  have hr : r + (t+1) • c = r + t • c + c := by rw [add_smul, one_smul, add_assoc]
  have hw : w + t • c + (t+1) • r = w + t • r + (r + t • c) := by
    rw [add_smul, one_smul]
    ac_rfl
  have hb : b - (t+1) • a = b - t • a - a := by rw [add_smul, one_smul, sub_add_eq_sub_sub]
  unfold gauged
  rw [hr, hw, hb, fourier_cycle, ← mul_assoc, ← AddChar.map_add_eq_mul, step_exp,
    AddChar.map_add_eq_mul, mul_assoc]

/-- A scalar multiple of the Pauli eigenspace projection, written using W^(-s). -/
def projected (e : AddChar K ℂ) (ψ : V n → ℂ) (c r a b : V n)
    (j t : K) (w : V n) : ℂ :=
  ∑ s : K, e (j*s + s * pair a w + 3*s^2 * pair a c) *
    gauged e ψ c r a b t (w + s • c)

theorem projected_step (e : AddChar K ℂ) (ψ : V n → ℂ) (c r a b : V n)
    (j t : K) (w : V n) :
    projected e ψ c r a b j (t+1) w =
      e (shiftPhase c r a b t + j*t) * projected e ψ c r a b j t w := by
  unfold projected
  rw [← Equiv.sum_comp (Equiv.addRight t), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Equiv.coe_addRight, add_smul, ← add_assoc w]
  rw [gauged_step, ← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul]
  congr 2
  rw [pair_add', pair_smul']
  linear_combination (s*t * pair a c) * five_zero

def primitive (h l t : K) : K :=
  -h*t*(t-1)*(2*t-1) + 3*l*t*(t-1)

theorem primitive_step (h l t : K) :
    primitive h l (t+1) = (-h*t^2 + l*t) + primitive h l t := by
  unfold primitive
  linear_combination (l*t-h*t^2) * five_zero

theorem projected_closed (e : AddChar K ℂ) (ψ : V n → ℂ) (c r a b : V n)
    (j t : K) (w : V n) :
    projected e ψ c r a b j t w =
      e (primitive (score c r a b) (slope c r a b + j) t) *
        projected e ψ c r a b j 0 w := by
  have aux (m : ℕ) : projected e ψ c r a b j m w =
      e (primitive (score c r a b) (slope c r a b + j) m) *
        projected e ψ c r a b j 0 w := by
    induction m with
    | zero => simp [primitive]
    | succ m ih =>
      rw [Nat.cast_succ, projected_step, ih, ← mul_assoc, ← AddChar.map_add_eq_mul,
        primitive_step]
      congr 2
      unfold shiftPhase
      ring
  simpa only [ZMod.natCast_zmod_val] using aux t.val

/-- The degree-at-most-two part of the integrated phase. -/
def lowPhase (h l t : K) : K := (3*h + 3*l)*t^2 - (h+3*l)*t

theorem phase_split (h l t : K) :
    primitive h l t = (-2*h) * t^3 + lowPhase h l t := by
  unfold primitive lowPhase
  ring

theorem rescale (h : K) (hh : h ≠ 0) : (-2*h)^4 = 1 := by
  revert h
  decide

def corrected (e : AddChar K ℂ) (ψ : V n → ℂ) (c r a b : V n)
    (j t : K) (w : V n) : ℂ :=
  let h := score c r a b
  let y := (-2*h)*t
  e (-lowPhase h (slope c r a b + j) y) * projected e ψ c r a b j y w

/-- Every accepted branch yields the exact same cubic ray, even when the
work registers have not been discarded. The scalar may be zero. -/
theorem exactOutput (e : AddChar K ℂ) (ψ : V n → ℂ) (c r a b : V n)
    (hh : score c r a b ≠ 0) (j t : K) (w : V n) :
    corrected e ψ c r a b j t w =
      e (t^3) * projected e ψ c r a b j 0 w := by
  unfold corrected
  dsimp only
  rw [projected_closed, phase_split, ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  rw [add_comm, add_neg_cancel_right, mul_pow, ← mul_assoc, ← pow_succ', rescale _ hh, one_mul]

#print axioms score_independent
#print axioms projected_step
#print axioms exactOutput
end Five
