import FiveLaw

noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

/-- The explicit bijection from the five Newton coefficients to the five copies. -/
def pascal (o : Words n) : Words n :=
  let (c,r,z,y,x) := o
  (x,x+y,x+(2:K) • y+z,x+(3:K) • y+(3:K) • z+r,x+(4:K) • y+(6:K) • z+(4:K) • r+c)

theorem pascal_injective : Function.Injective (pascal (n:=n)) := by
  rintro ⟨c,r,z,y,x⟩ ⟨c',r',z',y',x'⟩ h
  simp only [pascal, Prod.mk.injEq] at h
  rcases h with ⟨rfl,hy,hz,hr,hc⟩
  rw [add_right_inj] at hy
  subst y'
  rw [add_right_inj] at hz
  subst z'
  rw [add_right_inj] at hr
  subst r'
  rw [add_right_inj] at hc
  subst c'
  rfl

def phaseTerm (ψ : V n → ℂ) (u : Point n) (x : V n) : ℂ :=
  phase (pair u.2 x) * (ψ x * conj (ψ (x+u.1)))

def independent (ψ : V n → ℂ) (u v : Point n) (o : Words n) : ℂ :=
  let (x₀,x₁,x₂,x₃,x₄) := o
  phaseTerm ψ u x₀ *
    (phaseTerm ψ (u+v) x₁ *
      (phaseTerm ψ (u+(2:K) • v) x₂ *
        (phaseTerm ψ (u+(3:K) • v) x₃ * phaseTerm ψ (u+(4:K) • v) x₄)))

theorem phaseSum (u v : Point n) (c r z y x : V n) :
    mixed u v c r = pair u.2 x + (pair (u.2+v.2) (x+y) +
      (pair (u.2+(2:K) • v.2) (x+(2:K) • y+z) +
        (pair (u.2+(3:K) • v.2) (x+(3:K) • y+(3:K) • z+r) +
          pair (u.2+(4:K) • v.2) (x+(4:K) • y+(6:K) • z+(4:K) • r+c)))) := by
  simp only [mixed, pair_add, pair_add', pair_smul, pair_smul', pair_neg', pair_sub']
  linear_combination -(pair u.2 x+2*pair u.2 y+2*pair u.2 z+pair u.2 r+
    2*pair v.2 x+6*pair v.2 y+7*pair v.2 z+4*pair v.2 r+pair v.2 c) * five_zero

lemma product_formula (ψ : V n → ℂ) (u v : Point n) (c r z y x : V n) :
    phase (mixed u v c r) * (raw ψ x y z r c * conj (raw ψ (x+u.1) (y+v.1) z r c)) =
      independent ψ u v (pascal (c,r,z,y,x)) := by
  have e1 : x+u.1+(y+v.1) = x+y+(u.1+v.1) := by ac_rfl
  have e2 : x+u.1+(2:K) • (y+v.1)+z = x+(2:K) • y+z+(u.1+(2:K) • v.1) := by
    rw [smul_add]; ac_rfl
  have e3 : x+u.1+(3:K) • (y+v.1)+(3:K) • z+r =
      x+(3:K) • y+(3:K) • z+r+(u.1+(3:K) • v.1) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e4 : x+u.1+(4:K) • (y+v.1)+(6:K) • z+(4:K) • r+c =
      x+(4:K) • y+(6:K) • z+(4:K) • r+c+(u.1+(4:K) • v.1) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [phaseSum]
  simp only [AddChar.map_add_eq_mul, independent, pascal, phaseTerm, raw, map_mul,
    e1,e2,e3,e4, Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd]
  ring

theorem five_prod {M : Type} [CommMonoid M] (f : K → M) :
    ∏ j, f j = f 0 * (f 1 * (f 2 * (f 3 * f 4))) := by
  rw [show (univ : Finset K) = {0,1,2,3,4} by decide]
  rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), prod_singleton]

theorem joint_moments (ψ : V n → ℂ) (u v : Point n) :
    law ψ (fun S H => phase (bracket u S + bracket v H)) =
    ∏ j : K, expect ψ (u+j • v) := by
  rw [law_cross]
  have hs : ∑ o : Words n, independent ψ u v (pascal o) =
      ∑ o : Words n, independent ψ u v o :=
    Equiv.sum_comp (Equiv.ofBijective pascal
      (Finite.injective_iff_bijective.mp pascal_injective)) (independent ψ u v)
  simp only [Words, Fintype.sum_prod_type] at hs
  simp_rw [product_formula]
  rw [hs, five_prod, zero_smul, add_zero, one_smul]
  simp only [independent, expect, phaseTerm, ← Finset.mul_sum, ← Finset.sum_mul]

#print axioms joint_moments
end Five
