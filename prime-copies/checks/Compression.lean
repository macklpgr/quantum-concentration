import Std
/-!
Compression of exponential multiplicities. A block contains k identical
copies of a coefficient with valuation u. Each division by p contributes
the quotient to the factorial sum and the remainder to the digit sum.
The arithmetic here uses p > 1. Interpreting the sum of quotients as the
p-adic valuation of k! uses primality and is justified in the text.
-/
namespace Compression

variable {p : Nat} (hp : 1 < p)

/-- Base-p digit sum and sum of the successive positive quotients. -/
def digits (hp : 1 < p) (k : Nat) : Nat × Nat :=
  if _h : 0 < k then
    let rest := digits hp (k / p)
    (k % p + rest.1, k / p + rest.2)
  else (0, 0)
termination_by k
decreasing_by exact Nat.div_lt_self _h hp

theorem digits_spec (k : Nat) :
    (digits hp k).1 + (p-1)*(digits hp k).2 = k ∧
    ((digits hp k).1 = 0 ↔ k = 0) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [digits]
    split
    · rename_i h
      have hi := ih (k / p) (Nat.div_lt_self h hp)
      have div := Nat.div_add_mod k p
      have ee : (p-1)*(k/p) + k/p = p*(k/p) := by
        rw [← Nat.succ_mul, show (p-1).succ = p by omega]
      simp only [Nat.mul_add]
      constructor
      · calc
          _ = (p-1)*(k/p) + ((digits hp (k/p)).1 + (p-1)*(digits hp (k/p)).2) + k % p := by ac_rfl
          _ = k := by rw [hi.1, ee, div]
      · simp only [Nat.add_eq_zero, hi.2]
        constructor
        · rintro ⟨h₁,h₂⟩
          rw [h₁,h₂,Nat.mul_zero] at div
          omega
        · omega
    · simp_all

theorem digits_le (k : Nat) : (digits hp k).1 ≤ k := by
  have f := (digits_spec hp k).1
  omega


/-- A repeated exponential coefficient at a scaled, finite valuation. -/
structure Block where
  k : Nat
  u : Int

def count (bs : List Block) : Nat := (bs.map Block.k).sum

def kept (hp : 1 < p) (bs : List Block) : Nat :=
  (bs.map (fun b => (digits hp b.k).1)).sum

def full (hp : 1 < p) (j : Int) (bs : List Block) : Int :=
  (bs.map (fun b => (b.k : Int)*b.u -
      (((p-1)*(digits hp b.k).2 : Nat) : Int)*j)).sum

def reduced (hp : 1 < p) (bs : List Block) : Int :=
  (bs.map (fun b => ((digits hp b.k).1 : Int)*b.u)).sum

def surcharge (hp : 1 < p) (j : Int) (bs : List Block) : Int :=
  (bs.map (fun b => ((b.k - (digits hp b.k).1 : Nat) : Int)*(b.u-j))).sum

theorem compression (j : Int) (bs : List Block) (large : ∀ b ∈ bs, j < b.u) :
    full hp j bs = reduced hp bs + surcharge hp j bs ∧
    kept hp bs ≤ count bs ∧ (kept hp bs = 0 ↔ count bs = 0) ∧
    0 ≤ surcharge hp j bs ∧ (surcharge hp j bs = 0 ↔ kept hp bs = count bs) := by
  induction bs with
  | nil => simp [full, reduced, surcharge, kept, count]
  | cons b bs ih =>
    have hb := large b (by simp)
    obtain ⟨cost, n, z, nn, exactCost⟩ := ih
        (fun c hc => large c (List.mem_cons_of_mem _ hc))
    have hle := digits_le hp b.k
    have hz := (digits_spec hp b.k).2
    have hc : (p-1)*(digits hp b.k).2 = b.k - (digits hp b.k).1 :=
      Nat.eq_sub_of_add_eq ((Nat.add_comm _ _).trans (digits_spec hp b.k).1)
    have eq : (b.k : Int)*b.u - (((p-1)*(digits hp b.k).2 : Nat) : Int)*j =
        ((digits hp b.k).1 : Int)*b.u +
           ((b.k-(digits hp b.k).1 : Nat) : Int)*(b.u-j) := by
      rw [hc, Int.mul_sub, ← Int.add_sub_assoc, ← Int.add_mul,
          ← Int.natCast_add, Nat.add_sub_of_le hle]
    have hpay : 0 ≤ ((b.k - (digits hp b.k).1 : Nat) : Int)*(b.u-j) ∧
        (((b.k - (digits hp b.k).1 : Nat) : Int)*(b.u-j) = 0 ↔
         (digits hp b.k).1 = b.k) := by
      by_cases h : (digits hp b.k).1 = b.k
      · simp [h]
      · have pos := Int.mul_pos (show 0 < ((b.k-(digits hp b.k).1 : Nat) : Int) by omega)
                  (show 0 < b.u-j by omega)
        omega
    simp only [full, reduced, surcharge, kept, count] at *
    simp only [List.map_cons, List.sum_cons]
    omega


/-- Twice the total cost before the Fourier sum is at least K*j.
Division by p subsequently subtracts exactly (p-1)*j from the cost. -/
theorem tail_bound (j : Int) (hj : 0 < j) (bs : List Block)
    (large : ∀ b ∈ bs, 3*j ≤ 2*b.u) :
    (count bs : Int)*j ≤ 2 * full hp j bs := by
  induction bs with
  | nil => simp [count, full]
  | cons b bs ih =>
    have hb := large b (by simp)
    have rest := ih (fun c hc => large c (List.mem_cons_of_mem _ hc))
    have cost : ((b.k : Int)*j) ≤ 2*((b.k : Int)*b.u -
        (((p-1)*(digits hp b.k).2 : Nat) : Int)*j) := by
      have small : ((p-1)*(digits hp b.k).2) ≤ b.k := by
        have h := (digits_spec hp b.k).1
        omega
      have h₁ := Int.mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg b.k)
      have h₂ := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr small) (show 0 ≤ j by omega)
      rw [Int.mul_left_comm, Int.mul_left_comm _ 2 b.u] at h₁
      omega
    simp only [full, count] at rest ⊢
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.add_mul]
    omega

theorem positive_single (j : Int) (bs : List Block) (large : ∀ b ∈ bs, j < b.u)
    (nonlinear : 2 ≤ count bs) (one : kept hp bs = 1) : 0 < surcharge hp j bs := by
  have h := compression hp j bs large
  omega

#print axioms positive_single
#print axioms tail_bound
#print axioms digits_spec
#print axioms compression

end Compression
