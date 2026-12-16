import Compression
import Cancellation
/-!
Transport from the original multiplicities to the comparison theorem.
Indices in both variables are multiples of the same scale j. The function
rep uses 3m to represent the trivial character. The input list need not
be sorted. Nothing here evaluates a p-adic sum.
-/
namespace Cubic
open Compression

structure Power where
  a : Atom
  k : Nat

variable {p : Nat} (hp : 1 < p) {m j : Int} {W : Int → Int}

def blocks (ys : List Power) : List Block :=
  ys.map (fun y => ⟨y.k, y.a.u⟩)

def atoms (hp : 1 < p) (ys : List Power) : List Atom :=
  ys.flatMap (fun y => List.replicate (digits hp y.k).1 y.a)

def rep (m s : Int) := (s-1) % (3*m) + 1

def weighted (f : Atom → Int) (ys : List Power) : Int :=
  (ys.map (fun y => (y.k : Int)*f y.a)).sum

def total (f : Atom → Int) (xs : List Atom) := (xs.map f).sum

structure Raw (m j : Int) (W : Int → Int) (ys : List Power) : Prop where
  valid : ∀ y ∈ ys, Valid m W y.a
  scale : ∀ y ∈ ys, j ∣ y.a.d ∧ j ∣ y.a.e
  nonlinear : 2 ≤ count (blocks ys)

theorem count_kept (ys : List Power) :
    (atoms hp ys).length = kept hp (blocks ys) := by
  simp [atoms, List.length_flatMap, blocks, kept, Function.comp_def]

theorem replicate_total (f : Atom → Int) (xs : List Atom) (a : Atom) (n : Nat) :
    total f (List.replicate n a ++ xs) = (n : Int)*f a + total f xs := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    unfold total at *
    simp only [List.map_cons, List.sum_cons, ih, Int.natCast_add,
        Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem u_total (xs : List Atom) : uSum xs = total Atom.u xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [uSum, ih, total]

theorem e_total (xs : List Atom) : eSum xs = total Atom.e xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [eSum, ih, total]

theorem cost_kept (ys : List Power) :
    uSum (atoms hp ys) = reduced hp (blocks ys) := by
  rw [u_total]
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    simp only [atoms, List.flatMap_cons] at *
    rw [replicate_total, ih]
    simp [reduced, blocks]

theorem rep_bound {s : Int} (hm : 0 < m) (hs : 0 < s) :
    rep m s ≤ 3*m ∧ rep m s ≤ s ∧
    (3*m < s → rep m s ≤ s - 3*m) := by
  have pos : 0 < 3*m := by omega
  have h := Int.emod_lt_of_pos (s-1) pos
  have eq := Int.emod_add_mul_ediv (s-1) (3*m)
  have dn := Int.ediv_nonneg (show 0 ≤ s-1 by omega) (show 0 ≤ 3*m by omega)
  have nn := Int.mul_nonneg (show 0 ≤ 3*m by omega) dn
  unfold rep
  refine ⟨by omega, by omega, ?_⟩
  intro big
  have d := Int.le_ediv_of_mul_le (a := 1) (b := s-1) pos (by omega)
  have ge := Int.mul_le_mul_of_nonneg_left d (show 0 ≤ 3*m by omega)
  omega

private theorem transfer {x y d : Int} (hx : d ∣ x) (eq : x = y) : d ∣ y := eq ▸ hx

theorem retained_congruent (hm : 3*m = ((p-1 : Nat) : Int)*j)
    (f : Atom → Int) (ys : List Power) (scaled : ∀ y ∈ ys, j ∣ f y.a) :
    3*m ∣ weighted f ys - total f (atoms hp ys) := by
  induction ys with
  | nil => simp [weighted, total, atoms]
  | cons b ys ih =>
    have hi := ih (fun y hy => scaled y (List.mem_cons_of_mem _ hy))
    have hc : ((p-1 : Nat) : Int) ∣ (b.k : Int)-((digits hp b.k).1 : Int) := by
      rw [← Int.ofNat_sub (digits_le hp _), Int.ofNat_dvd]
      refine ⟨(digits hp b.k).2, ?_⟩
      have h := (digits_spec hp b.k).1
      omega
    have prod := Int.mul_dvd_mul hc (scaled b (by simp))
    rw [← hm, Int.sub_mul] at prod
    simp only [atoms, List.flatMap_cons, weighted, List.map_cons, List.sum_cons] at hi ⊢
    rw [replicate_total]
    have ans := Int.dvd_add prod hi
    apply transfer ans
    omega

theorem rep_agree {s t : Int} (div : 3*m ∣ s-t) : rep m s = rep m t := by
  unfold rep
  congr 1
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [show s-1-(t-1) = s-t by omega]
  exact Int.emod_eq_zero_of_dvd div

theorem grade_congruent (m : Int) (xs : List Atom) :
    3*m ∣ total Atom.d xs - grade m xs := by
  induction xs with
  | nil => simp [total, grade]
  | cons a xs ih =>
    simp only [total, List.map_cons, List.sum_cons, grade] at ih ⊢
    split
    · apply transfer ih
      omega
    · have ans := Int.dvd_add ih (Int.dvd_refl (3*m))
      apply transfer ans
      omega

theorem grade_range (hm : 0 < m) (xs : List Atom)
    (ok : ∀ a ∈ xs, Valid m W a) :
    0 ≤ grade m xs ∧ grade m xs ≤ 3*m ∧
      (xs ≠ [] → 0 < grade m xs) := by
  induction xs with
  | nil => simp [grade]; omega
  | cons a xs ih =>
    obtain ⟨lo, high, _⟩ := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))
    have lower := (ok a (by simp)).dlo
    have upper := (ok a (by simp)).dhi
    simp only [grade]
    split <;> omega

theorem grade_eq {xs : List Atom} (hm : 0 < m)
    (ok : ∀ a ∈ xs, Valid m W a) (ne : xs ≠ []) :
    rep m (total Atom.d xs) = grade m xs := by
  have hs := grade_range hm xs ok
  have pos := hs.2.2 ne
  rw [rep_agree (grade_congruent m xs)]
  unfold rep
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

def charge (hp : 1 < p) (m j : Int) (ys : List Power) : Int :=
  full hp j (blocks ys) - rep m (weighted Atom.e ys)

theorem raw_to_term {ys : List Power} (h : Data m j W)
    (hm : 3*m = ((p-1 : Nat) : Int)*j) (r : Raw m j W ys) :
    Term m W (atoms hp ys) (rep m (weighted Atom.e ys))
      (surcharge hp j (blocks ys)) ∧
    grade m (atoms hp ys) = rep m (weighted Atom.d ys) ∧
    charge hp m j ys = uSum (atoms hp ys) - rep m (weighted Atom.e ys) +
      surcharge hp j (blocks ys) ∧
    (surcharge hp j (blocks ys) = 0 → count (blocks ys) = (atoms hp ys).length) := by
  have jpos := h.hj
  have mj := h.hm
  have mp : 0 < m := by omega
  have big : ∀ b ∈ blocks ys, j < b.u := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have v := r.valid y hy
    have u := (atom_bounds h v).2.1
    have el := Int.le_of_dvd v.elo (r.scale y hy).2
    change j < y.a.u
    omega
  have ok : ∀ a ∈ atoms hp ys, Valid m W a := by
    intro a ha
    obtain ⟨y, hy, repmem⟩ := List.mem_flatMap.mp ha
    rw [(List.mem_replicate.mp repmem).2]
    exact r.valid y hy
  obtain ⟨cost, _, z, nn, zero⟩ := compression hp j (blocks ys) big
  have n := r.nonlinear
  have len := count_kept hp ys
  have ne : atoms hp ys ≠ [] := List.length_pos_iff.mp (by omega)
  have pos : 0 < eSum (atoms hp ys) := by
    suffices ∀ xs : List Atom, (∀ a ∈ xs, Valid m W a) → xs ≠ [] → 0 < eSum xs from
      this _ ok ne
    intro xs val nz
    induction xs with
    | nil => exact False.elim (nz rfl)
    | cons a xs ih =>
      have pa := (val a (by simp)).elo
      simp only [eSum]
      by_cases ex : xs = []
      · rw [ex, eSum, Int.add_zero]
        exact pa
      · have ih' := ih (fun b hb => val b (List.mem_cons_of_mem _ hb)) ex
        omega
  have ed := retained_congruent hp hm Atom.e ys (fun y hy => (r.scale y hy).2)
  have dd := retained_congruent hp hm Atom.d ys (fun y hy => (r.scale y hy).1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rep_agree ed, ← e_total]
    have bound := rep_bound mp pos
    refine ⟨ok, ne, bound.1, bound.2.1, bound.2.2, nn, ?_⟩
    intro a eq
    apply positive_single hp j _ big n
    rw [← len, eq]
    rfl
  · rw [rep_agree dd, grade_eq mp ok ne]
  · unfold charge
    rw [cost_kept, cost]
    omega
  · intro eq
    rw [len, (zero.mp eq)]

/-- Isolation with uncompressed input. The only assumed estimates on
individual coefficients are in Data and Valid. Both exponents are
computed from the original multiplicities. The charge already includes
the factorial cost and the net Fourier valuation. -/
theorem raw_isolation {d : Int} (h : Data m j W)
    (hm : 3*m = ((p-1 : Nat) : Int)*j) (lo : Minimum m W d) :
    (∀ ys, Raw m j W ys → rep m (weighted Atom.d ys) = d →
        W d < charge hp m j ys) ∨
    (W (2*m) = 0 ∧ 0 < W m ∧
        ∀ ys, Raw m j W ys → rep m (weighted Atom.d ys) = m →
        charge hp m j ys ≤ 0 →
        count (blocks ys) = 2 ∧ IsSquare m (atoms hp ys) ∧
        rep m (weighted Atom.e ys) = 2*m ∧ charge hp m j ys = 0) := by
  rcases isolation h lo with wins | sq
  · left
    intro ys r eq
    obtain ⟨v, g, c, _⟩ := raw_to_term hp h hm r
    rw [c]
    exact wins _ _ _ v (g.trans eq)
  · right
    refine ⟨sq.1, sq.2.1, ?_⟩
    intro ys r eq bad
    obtain ⟨v, g, c, noLoss⟩ := raw_to_term hp h hm r
    rw [c] at bad
    obtain ⟨isSq, t, z⟩ := sq.2.2 _ _ _ v (g.trans eq) bad
    refine ⟨?_, isSq, t, ?_⟩
    · unfold IsSquare at isSq
      rw [noLoss z, isSq]
      rfl
    · unfold IsSquare at isSq
      rw [c, t, z, isSq]
      simp only [uSum]
      omega

#print axioms retained_congruent
#print axioms raw_to_term
#print axioms raw_isolation

end Cubic
