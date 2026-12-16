import FiveUpper

/-! The common output ray is a genuine nonstabilizer. -/
noncomputable section
namespace Five
open Finset

def single : K ≃ V 1 where
  toFun x := fun _ => x
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by
    funext i
    rw [Subsingleton.elim i 0]

@[simp] lemma single_val (x : K) (i : Fin 1) : single x i = x := rfl
lemma from_val (x : V 1) : single (x 0) = x := single.apply_symm_apply x

def cubic (x : V 1) : ℂ := phase ((x 0)^3)

lemma phase_injective : Function.Injective phase := by
  intro x y h
  apply sub_eq_zero.mp
  have he : phase (x-y) = 1 := by
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul,h, ← AddChar.map_add_eq_mul,add_neg_cancel,
      AddChar.map_zero_eq_one]
  exact detect_phase one_ne_zero (by rw [he,one_mul])

lemma no_slope : ∀ q p j : K, (∀ t : K, (t+q)^3 = p*t+3*(p*q)-j+t^3) →
    q = 0 ∧ p = 0 := by decide

lemma no_weyl {u : Point 1} {j : K} (h : weyl u cubic = phase j • cubic) : u = 0 := by
  have he (t : K) := eigen_translate h (single t)
  have ht (t : K) : (t+u.1 0)^3 = u.2 0*t+3*(u.2 0*u.1 0)-j+t^3 := by
    apply phase_injective
    simpa only [cubic, Pi.add_apply, single_val,pair,Fin.sum_univ_one,
      ← AddChar.map_add_eq_mul] using he t
  obtain ⟨h₁,h₂⟩ := no_slope _ _ j ht
  apply Prod.ext
  · rw [← from_val u.1, h₁]; rfl
  · rw [← from_val u.2, h₂]; rfl

theorem cubic_magic : ¬ stabilizer cubic := by
  rintro ⟨_,L,h,he⟩
  have hz (u : Point 1) (hu : u ∈ L) : u = 0 := by
    obtain ⟨_,hj⟩ := he u hu
    exact no_weyl hj
  have hm : (single 1, (0:V 1)) ∈ L := (h _).mpr (fun u hu => by rw [hz u hu, bracket_zero])
  have hf := congrArg (fun x : Point 1 => x.1 0) (hz _ hm)
  exact one_ne_zero (α := K) hf

#print axioms cubic_magic
end Five
