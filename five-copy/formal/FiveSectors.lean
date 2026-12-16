import FiveAtoms

/-! Three sectors of the tensor product, with exact squared norms. -/
noncomputable section
namespace Five
open Finset
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X]

def vacuum (L : Finset X) (v : K → X) := ∀ i, v i ∈ L
def far (L : Finset X) (v : K → X) := ∀ i, v i ∉ L
def loneAt (L : Finset X) (v : K → X) (j : K) :=
  v j ∉ L ∧ ∀ i, i ≠ j → v i ∈ L
def lone (L : Finset X) (v : K → X) := ∃ j, loneAt L v j

def inMass (L : Finset X) (f : X → ℂ) := ∑ x, if x ∈ L then ‖f x‖^2 else 0
def outMass (L : Finset X) (f : X → ℂ) := ∑ x, if x ∉ L then ‖f x‖^2 else 0
def restricted (f : X → ℂ) (p : (K → X) → Prop) (v : K → X) : ℝ :=
  if p v then ‖tensor f v‖ else 0

lemma in_out (L : Finset X) (f : X → ℂ) :
    inMass L f + outMass L f = ∑ x, ‖f x‖^2 := by
  rw [inMass,outMass,← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  by_cases h : x ∈ L <;> simp [h]

omit [DecidableEq X] in
lemma sector_total (f : X → ℂ) (r : K → X → Prop) [∀ i x, Decidable (r i x)] (p : (K → X) → Prop)
    (hp : ∀ v, p v ↔ ∀ i, r i (v i)) :
    (∑ v, restricted f p v ^2) = ∏ i, ∑ x, if r i x then ‖f x‖^2 else 0 := by
  rw [Fintype.prod_sum (fun i x => if r i x then ‖f x‖^2 else 0)]
  refine sum_congr rfl (fun v _ => ?_)
  rw [prod_ite_zero]
  simp only [restricted, hp, ite_pow, zero_pow (by decide : 2 ≠ 0), tensor_norm, mem_univ,
    forall_const]

lemma vacuum_total (f : X → ℂ) (L : Finset X) :
    (∑ v, restricted f (vacuum L) v ^2) = inMass L f ^5 := by
  rw [sector_total f (fun _ x => x ∈ L) (vacuum L) (fun _ => Iff.rfl)]
  simp only [prod_const, card_univ, K, ZMod.card, inMass]

lemma far_total (f : X → ℂ) (L : Finset X) :
    (∑ v, restricted f (far L) v ^2) = outMass L f ^5 := by
  rw [sector_total f (fun _ x => x ∉ L) (far L) (fun _ => Iff.rfl)]
  simp only [prod_const, card_univ, K, ZMod.card, outMass]

lemma at_total (f : X → ℂ) (L : Finset X) (j : K) :
    (∑ v, restricted f (fun v => loneAt L v j) v ^2) =
      inMass L f ^4 * outMass L f := by
  let r (i : K) (x : X) := if i = j then x ∉ L else x ∈ L
  letI dr : ∀ i x, Decidable (r i x) := fun i x => Classical.propDecidable (r i x)
  have hp (v : K → X) : loneAt L v j ↔ ∀ i, r i (v i) := by
    constructor
    · rintro ⟨hj,hi⟩ i
      by_cases h : i=j
      · simpa only [h,r,↓reduceIte] using hj
      simpa only [r, if_neg h] using hi i h
    intro h
    exact ⟨by simpa only [r,↓reduceIte] using h j,fun i hi => by
      simpa only [r, if_neg hi] using h i⟩
  rw [sector_total f r _ hp, ← prod_erase_mul _ _ (mem_univ j)]
  have hh (i : K) (hi : i ∈ univ.erase j) :
      (∑ x, if r i x then ‖f x‖^2 else 0) = inMass L f := by
    refine sum_congr rfl (fun x _ => ?_)
    by_cases h : x ∈ L <;> simp [r, (mem_erase.mp hi).1, h]
  rw [prod_congr rfl hh,prod_const,card_erase_of_mem (mem_univ j)]
  rw [card_univ, show Fintype.card K = 5 from ZMod.card 5]
  congr 1
  refine sum_congr rfl (fun x _ => ?_)
  by_cases h : x ∈ L <;> simp [r,h]

theorem lone_total (f : X → ℂ) (L : Finset X) :
    (∑ v, restricted f (lone L) v ^2) = 5 * inMass L f ^4 * outMass L f := by
  have h (v : K → X) : restricted f (lone L) v ^2 =
      ∑ j, restricted f (fun w => loneAt L w j) v ^2 := by
    by_cases hv : lone L v
    · obtain ⟨j,hj⟩ := hv
      rw [sum_eq_single j]
      · simp only [restricted, if_pos (show lone L v from ⟨j,hj⟩),if_pos hj]
      · intro i _ hi
        have hh : ¬ loneAt L v i := fun ht => ht.1 (hj.2 i hi)
        simp [restricted,hh]
      simp
    have hj (j : K) : ¬ loneAt L v j := fun ht => hv ⟨j,ht⟩
    simp [restricted,hv,hj]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [at_total]
  simp only [sum_const, card_univ, K, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

#print axioms lone_total
end Five
