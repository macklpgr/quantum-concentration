import FiveSectors

/-! One direction outside a Lagrangian becomes five, in either direction. -/
noncomputable section
namespace Five
open Finset
variable {n : ℕ} {L : Finset (Point n)} {v : K → Point n}

lemma bracket_sum (u : Point n) (w : K → Point n) :
    bracket u (∑ i, w i) = ∑ i, bracket u (w i) := by
  simp only [bracket, Prod.fst_sum, Prod.snd_sum, pair_sum, pair_sum', sum_sub_distrib]

lemma bracket_tilt (u : Point n) (a : K) (w : K → Point n) (i : K) :
    bracket u (tilt a w i) = bracket u (w i) +
      a * (i * (∑ j, bracket u (w j)) - ∑ j, j * bracket u (w j)) := by
  simp only [tilt, bracket_add, bracket_smul', ← bracket_shift, bracket_sum]

lemma vacuum_tilt (hL : full L) (a : K) (h : vacuum L v) :
    vacuum L (tilt a v) := by
  intro i
  apply (hL _).mpr
  intro u hu
  simp only [bracket_tilt, fun j => hL.iso u hu (v j) (h j), sum_const_zero,
    mul_zero, sub_zero, add_zero]

theorem lone_tilt (hL : full L) (a : K) (ha : a ≠ 0) (h : lone L v) :
    far L (tilt a v) := by
  obtain ⟨j,hj,hs⟩ := h
  rw [hL] at hj
  push Not at hj
  obtain ⟨u,hu,hj⟩ := hj
  have he (i : K) (hi : i ≠ j) : bracket u (v i) = 0 := hL.iso u hu _ (hs i hi)
  have h0 : (∑ i, bracket u (v i)) = bracket u (v j) :=
    sum_eq_single_of_mem j (mem_univ _) (fun i _ hi => he i hi)
  have h1 : (∑ i, i * bracket u (v i)) = j * bracket u (v j) :=
    sum_eq_single_of_mem j (mem_univ _) (fun i _ hi => by rw [he i hi,mul_zero])
  intro i hi
  have hx := hL.iso u hu _ hi
  rw [bracket_tilt,h0,h1,← sub_mul] at hx
  by_cases hij : i=j
  · rw [hij,sub_self,zero_mul,mul_zero,add_zero] at hx
    exact hj hx
  rw [he i hij,zero_add] at hx
  exact mul_ne_zero ha (mul_ne_zero (sub_ne_zero.mpr hij) hj) hx

#print axioms lone_tilt
end Five
