import Std

/-!
Integer form of the nonlinear comparison in "Exact cubic phase
concentration in prime dimension". All valuations and indices are
multiplied by a common positive ramification index. Thus 'j' denotes
the scaled index 1, 'm' denotes the scaled (p-1)/3, and 'W' is w_d.
A finite sentinel may stand for an infinite W. Only finite atoms occur.

The analytic inputs, including the exact valuation of the linear
coefficient and the nonzero square, are proved on paper. The theorem
below reasons about every finite list of factors after digit reduction.
-/
namespace Cubic

structure Atom where
  d : Int   -- character of the scale A
  e : Int   -- exponent of the lifted Fourier variable
  u : Int   -- valuation before Fourier summation
  deriving Repr

def Base (m : Int) (x : Atom) : Prop :=
  x.e = x.d - m ∨ x.e = x.d + 2*m

structure Data (m j : Int) (W : Int → Int) : Prop where
  hj : 0 < j
  hm : j < m
  logs : ∀ d, 0 < d → d ≤ 3*m →
    (d = j ∧ -m-j ≤ 2*W d) ∨ (d ≠ j ∧ 2*m-d ≤ 2*W d)

structure Valid (m : Int) (W : Int → Int) (x : Atom) : Prop where
  dlo : 0 < x.d
  dhi : x.d ≤ 3*m
  elo : 0 < x.e
  ehi : x.e ≤ 3*m
  scale : x.e = x.d - 2*m ∨ x.e = x.d - m ∨ x.e = x.d ∨
    x.e = x.d + m ∨ x.e = x.d + 2*m
  integral : W x.d + x.d - m ≤ x.u
  reduction : x.d - m < x.e → W x.d + x.d + 2*m ≤ x.u

def eSum : List Atom → Int
  | [] => 0
  | a :: xs => a.e + eSum xs

def uSum : List Atom → Int
  | [] => 0
  | a :: xs => a.u + uSum xs

def grade (m : Int) : List Atom → Int
  | [] => 0
  | a :: xs =>
    let s := a.d + grade m xs
    if s ≤ 3*m then s else s - 3*m

/-- 't' is the representative S* of the total e exponent. Only its bounds and
a one-wrap inequality are needed. 'extra' is the
net cost of the digit reduction. -/
structure Term (m : Int) (W : Int → Int) (xs : List Atom) (t extra : Int) : Prop where
  each : ∀ x ∈ xs, Valid m W x
  nonempty : xs ≠ []
  cap : t ≤ 3*m
  raw : t ≤ eSum xs
  wrap : 3*m < eSum xs → t ≤ eSum xs - 3*m
  nonneg : 0 ≤ extra
  single : ∀ x, xs = [x] → 0 < extra

variable {m j : Int} {W : Int → Int} {a b : Atom} {xs : List Atom}
  {t extra : Int}

theorem atom_bounds (h : Data m j W) (v : Valid m W a) :
    W a.d ≤ a.u - a.e ∧ m + a.e ≤ 2*a.u ∧
    (Base m a ∨ (W a.d + m ≤ a.u - a.e ∧ 2*m + a.e ≤ 2*a.u)) := by
  have h₁ := h.logs a.d v.dlo v.dhi
  have h₂ := h.hm
  have h₃ := h.hj
  rcases v with ⟨_, _, _, _, _, _, _⟩
  unfold Base
  omega

theorem wide (h : Data m j W) (v : ∀ x ∈ xs, Valid m W x) :
    (xs.length : Int) * m + eSum xs ≤ 2*uSum xs := by
  induction xs with
  | nil => simp [uSum, eSum]
  | cons a xs ih =>
    have ha := (atom_bounds h (v a (by simp))).2.1
    have ht := ih (fun x hx => v x (by simp [hx]))
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one,
               Int.add_mul, Int.one_mul, eSum, uSum]
    omega


def Minimum (m : Int) (W : Int → Int) (d : Int) : Prop :=
  0 < d ∧ d ≤ 3*m ∧ ∀ i, 0 < i → i ≤ 3*m → W d ≤ W i

theorem negative_pair (h : Data m j W) (v : Term m W [a,b] t extra)
    (neg : W (grade m [a,b]) < 0) :
    0 ≤ uSum [a,b] - t + extra := by
  have va := v.each a (by simp)
  have vb := v.each b (by simp)
  have ha := atom_bounds h va
  have hb := atom_bounds h vb
  have cap := v.cap
  have raw := v.raw
  have nn := v.nonneg
  have hj := h.hj
  have hm := h.hm
  have ad := va.dhi
  have bd := vb.dhi
  have wr := v.wrap
  simp only [uSum, eSum, Int.add_zero] at raw wr ⊢
  by_cases bad : 0 ≤ a.u + b.u - t + extra
  · exact bad
  have both : Base m a ∧ Base m b := by
    rcases ha.2.2 with x|x <;> rcases hb.2.2 with y|y
    · exact ⟨x,y⟩
    all_goals omega
  have len : 2*m < a.e + b.e ∧ a.e + b.e ≤ 3*m := by omega
  have dg : grade m [a,b] = a.e + b.e - m := by
    unfold Base at both
    simp only [grade, Int.add_zero, if_pos bd]
    have al := va.dlo
    have bl := vb.dlo
    split <;> omega
  have eq := h.logs (grade m [a,b]) (by omega) (by omega)
  omega

theorem strict_negative (h : Data m j W) (v : Term m W xs t extra)
    (lo : Minimum m W (grade m xs)) (neg : W (grade m xs) < 0) :
    W (grade m xs) < uSum xs - t + extra := by
  have raw := v.raw
  have cap := v.cap
  have nn := v.nonneg
  match xs with
  | [] => exact False.elim (v.nonempty rfl)
  | [x] =>
    have vx := v.each x (by simp)
    have p := v.single x rfl
    have lb := (atom_bounds h vx).1
    have l := lo.2.2 x.d vx.dlo vx.dhi
    simp only [uSum, eSum] at raw ⊢
    omega
  | [x,y] => exact Int.lt_of_lt_of_le neg (negative_pair h v neg)
  | x :: y :: z :: rest =>
    have big := wide h v.each
    have h₀ := h.hj
    have h₁ := h.hm
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one,
               Int.add_mul, Int.one_mul] at big
    have ge := Int.mul_nonneg (Int.natCast_nonneg rest.length) (show 0 ≤ m by omega)
    omega

theorem strict_positive (h : Data m j W) (v : Term m W xs t extra)
    (lo : Minimum m W (grade m xs)) (pos : 0 < W (grade m xs)) :
    W (grade m xs) < uSum xs - t + extra := by
  have raw := v.raw
  have nn := v.nonneg
  have all : ∀ ys : List Atom, (∀ x ∈ ys, Valid m W x) →
      ys ≠ [] → W (grade m xs) ≤ uSum ys - eSum ys := by
    intro ys
    induction ys with
    | nil => simp
    | cons a ys ih =>
      intro ok _
      have va := ok a (by simp)
      have l := lo.2.2 a.d va.dlo va.dhi
      have lb := (atom_bounds h va).1
      simp only [uSum, eSum]
      by_cases e : ys = []
      · simp only [e, uSum, eSum]; omega
      have t₀ := ih (fun x hx => ok x (by simp [hx])) e
      omega
  match xs with
  | [] => exact False.elim (v.nonempty rfl)
  | [x] =>
    have g := all [x] v.each v.nonempty
    have p := v.single x rfl
    omega
  | x :: y :: ys =>
    have vx := v.each x (by simp)
    have lb := (atom_bounds h vx).1
    have l := lo.2.2 x.d vx.dlo vx.dhi
    have tail := all (y :: ys) (fun z hz => v.each z (List.mem_cons_of_mem _ hz)) (by simp)
    simp only [uSum, eSum] at tail
    simp only [uSum, eSum] at raw ⊢
    omega


def Nonnegative (m : Int) (W : Int → Int) : Prop :=
  ∀ d, 0 < d → d ≤ 3*m → 0 ≤ W d

theorem cost_nonneg (h : Data m j W) (nn : Nonnegative m W)
    (ok : ∀ x ∈ xs, Valid m W x) : eSum xs ≤ uSum xs := by
  induction xs with
  | nil => simp [eSum, uSum]
  | cons x xs ih =>
    have vx := ok x (by simp)
    have l := nn x.d vx.dlo vx.dhi
    have bound := (atom_bounds h vx).1
    have tail := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    simp only [eSum, uSum]
    omega

theorem tie_atoms (h : Data m j W) (nn : Nonnegative m W)
    (ok : ∀ x ∈ xs, Valid m W x) (le : uSum xs ≤ eSum xs) :
    ∀ x ∈ xs, W x.d = 0 ∧ x.u = x.e ∧ m ≤ x.e ∧
      (x.d = x.e + m ∨ x.e = 2*m + j) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have vx := ok x (by simp)
    have l := nn x.d vx.dlo vx.dhi
    have bound := atom_bounds h vx
    have log := h.logs x.d vx.dlo vx.dhi
    have hm := h.hm
    have hj := h.hj
    have hi := vx.ehi
    have ok' : ∀ y ∈ xs, Valid m W y := fun y hy => ok y (List.mem_cons_of_mem _ hy)
    have tail := cost_nonneg h nn ok'
    simp only [eSum, uSum] at le
    intro y hy
    rcases List.mem_cons.mp hy with eq | mem
    · subst y
      unfold Base at bound
      omega
    · exact ih ok' (by omega) y mem

def IsSquare (m : Int) (xs : List Atom) : Prop :=
  xs = [⟨2*m,m,m⟩,⟨2*m,m,m⟩]

/-- A nonlinear term of nonpositive cost either has grade m and is
the distinguished square, or it cannot tie a zero linear coefficient
unless W(2m) itself vanishes. -/
theorem tie (h : Data m j W) (nn : Nonnegative m W)
    (v : Term m W xs t extra) (le : uSum xs - t + extra ≤ 0) :
    (grade m xs = m → IsSquare m xs ∧ t = 2*m ∧ extra = 0) ∧
    (W (grade m xs) = 0 → W (2*m) = 0) := by
  have low := cost_nonneg h nn v.each
  have raw := v.raw
  have cap := v.cap
  have ne := v.nonneg
  have ok := tie_atoms h nn v.each (by omega)
  have hm := h.hm
  have hj := h.hj
  match xs with
  | [] => exact False.elim (v.nonempty rfl)
  | [x] => have p := v.single x rfl; omega
  | [x,y] =>
    have hx := ok x (by simp)
    have hy := ok y (by simp)
    simp only [uSum, eSum, Int.add_zero] at low raw le
    have g : grade m [x,y] = x.e + y.e - m := by
      simp only [grade, Int.add_zero]
      split <;> split <;> omega
    constructor
    · intro hg
      have ex : x = ⟨2*m,m,m⟩ := by
        cases x
        simp only at hx g raw low le
        congr 1 <;> omega
      have ey : y = ⟨2*m,m,m⟩ := by
        cases y
        simp only at hy g raw low le
        congr 1 <;> omega
      exact ⟨by rw [ex,ey]; rfl, by omega, by omega⟩
    · intro hz
      have log := h.logs (grade m [x,y]) (by omega) (by omega)
      have e : grade m [x,y] = 2*m := by omega
      rw [← e]; exact hz
  | [x,y,z] =>
    have hx := ok x (by simp)
    have hy := ok y (by simp)
    have hz := ok z (by simp)
    simp only [uSum, eSum, Int.add_zero] at low raw le
    have dx : x.d = 2*m := by omega
    have dy : y.d = 2*m := by omega
    have dz : z.d = 2*m := by omega
    have g : grade m [x,y,z] = 3*m := by
      simp only [grade, dx, dy, dz, Int.add_zero]
      split <;> split <;> split <;> omega
    exact ⟨by omega, fun _ => dx ▸ hx.1⟩
  | x :: y :: z :: k :: rest =>
    have big := wide h v.each
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one,
               Int.add_mul, Int.one_mul] at big
    have ge := Int.mul_nonneg (Int.natCast_nonneg rest.length) (show 0 ≤ m by omega)
    omega


def LinearWins (m : Int) (W : Int → Int) (d : Int) : Prop :=
  ∀ (xs : List Atom) (t extra : Int), Term m W xs t extra →
    grade m xs = d → W d < uSum xs - t + extra

def SquareWins (m : Int) (W : Int → Int) : Prop :=
  W (2*m) = 0 ∧ 0 < W m ∧
    ∀ (xs : List Atom) (t extra : Int), Term m W xs t extra →
      grade m xs = m → uSum xs - t + extra ≤ 0 →
      IsSquare m xs ∧ t = 2*m ∧ extra = 0

/-- A minimal linear coefficient is isolated in its character, or
the only nonlinear term that could have nonpositive valuation at
character m is the specified square. -/
theorem isolation {d : Int} (h : Data m j W) (lo : Minimum m W d) :
    LinearWins m W d ∨ SquareWins m W := by
  by_cases neg : W d < 0
  · left
    intro ys z cost v g
    subst d
    exact strict_negative h v lo neg
  by_cases pos : 0 < W d
  · left
    intro ys z cost v g
    subst d
    exact strict_positive h v lo pos
  have e : W d = 0 := by omega
  have nn : Nonnegative m W := by
    intro i il ih
    have low := lo.2.2 i il ih
    omega
  by_cases double : W (2*m) = 0
  · right
    have hj := h.hj
    have hm := h.hm
    have l := h.logs m (by omega) (by omega)
    refine ⟨double, by omega, ?_⟩
    intro ys z cost v g bad
    exact (tie h nn v bad).1 g
  · left
    intro ys z cost v g
    by_cases bad : uSum ys - z + cost ≤ 0
    · exact False.elim (double ((tie h nn v bad).2 (g.symm ▸ e)))
    omega

#print axioms atom_bounds
#print axioms strict_negative
#print axioms strict_positive
#print axioms tie
#print axioms isolation

end Cubic
