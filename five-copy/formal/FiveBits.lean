import FiveMagic

/-! A worked one-site family. Every pair of supported words has differences
among 0, 1, −1, ruling out all nonconstant affine shifts. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset

def bits (ψ : State 1) : Prop := ∀ x, ψ x ≠ 0 → x 0 = 0 ∨ x 0 = 1
def bit (t : K) : Prop := t = 0 ∨ t = 1
def diff (t : K) : Prop := t = 0 ∨ t = 1 ∨ t = -1
instance (t : K) : Decidable (bit t) := by unfold bit; infer_instance
instance (t : K) : Decidable (diff t) := by unfold diff; infer_instance

lemma const_test : ∀ x y z r : K, bit x → bit (x+y) → bit (x+2*y+z) →
    bit (x+3*y+3*z+r) → bit (x+4*y+6*z+4*r) → y = 0 ∧ z = 0 ∧ r = 0 := by decide

lemma diff_test : ∀ x y : K, bit x → bit (x+y) → diff y := by decide

lemma slope_test : ∀ u v : K, diff u → diff (u+v) → diff (u+2*v) →
    diff (u+3*v) → diff (u+4*v) → v=0 := by decide

lemma zero_single {x : V 1} (h : x 0 = 0) : x=0 := by rw [← from_val x,h]; rfl

lemma bits_constant {ψ : State 1} (h : bits ψ) {x y z r : V 1}
    (hu : raw ψ x y z r 0 ≠ 0) : y=0 ∧ z=0 ∧ r=0 := by
  simp only [raw, add_zero, ne_eq,mul_eq_zero, not_or] at hu
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hu
  obtain ⟨hy,hz,hr⟩ := const_test (x 0) (y 0) (z 0) (r 0) (h _ h₀) (h _ h₁)
    (h _ h₂) (h _ h₃) (h _ h₄)
  exact ⟨zero_single hy,zero_single hz,zero_single hr⟩

lemma bits_slope {ψ : State 1} (h : bits ψ) {x y z r c u v : V 1}
    (ha : raw ψ x y z r c ≠ 0) (hb : raw ψ (x+u) (y+v) z r c ≠ 0) : v=0 := by
  have a (t : K) (q : V 1) :
      x+u+t • (y+v)+q = x+t • y+q+(u+t • v) := by rw [smul_add]; ac_rfl
  have a1 : x+u+(y+v) = x+y+(u+v) := by ac_rfl
  have a3 : x+u+(3:K) • (y+v)+(3:K) • z+r =
      x+(3:K) • y+(3:K) • z+r+(u+(3:K) • v) := by rw [a 3,add_right_comm _ (u+_) r]
  have a4 : x+u+(4:K) • (y+v)+(6:K) • z+(4:K) • r+c =
      x+(4:K) • y+(6:K) • z+(4:K) • r+c+(u+(4:K) • v) := by rw [a 4,add_right_comm _ (u+_) ((4:K) • r),add_right_comm _ (u+_) c]
  simp only [raw,ne_eq,mul_eq_zero,not_or] at ha hb
  rw [a1,a 2 z,a3,a4] at hb
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := ha
  obtain ⟨⟨⟨⟨k₀,k₁⟩,k₂⟩,k₃⟩,k₄⟩ := hb
  have diff0 (s t : V 1) (hs : ψ s ≠ 0) (ht : ψ (s+t) ≠ 0) : diff (t 0) :=
    diff_test (s 0) (t 0) (h s hs) (h _ ht)
  exact zero_single (slope_test (u 0) (v 0) (diff0 _ _ h₀ k₀) (diff0 _ _ h₁ k₁)
    (diff0 _ _ h₂ k₂) (diff0 _ _ h₃ k₃) (diff0 _ _ h₄ k₄))

end Five
