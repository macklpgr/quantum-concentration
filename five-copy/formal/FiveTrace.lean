import FiveShear

/-! Identify the nontrivial moment with a permutation overlap. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

def tensor {X : Type} (f : X → ℂ) (x : K → X) : ℂ := ∏ i, f (x i)

def unpack (o : Words n) (i : K) : V n :=
  if i = 0 then o.1 else if i = 1 then o.2.1 else if i = 2 then o.2.2.1
  else if i = 3 then o.2.2.2.1 else o.2.2.2.2

lemma pack_un (o : Words n) :
    (unpack o 0, unpack o 1, unpack o 2, unpack o 3, unpack o 4) = o := by
  simp +decide only [unpack, ↓reduceIte, Prod.mk.eta]

def newton : Words n ≃ (K → V n) :=
  Equiv.ofBijective (fun o => unpack (pascal o)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro x y h
      apply pascal_injective
      rw [← pack_un (pascal x), ← pack_un (pascal y)]
      change unpack (pascal x) = unpack (pascal y) at h
      rw [h]
    · simp only [Words, Fintype.card_prod, Fintype.card_fun, K, ZMod.card]
      ring)

lemma tensor_raw (ψ : State n) (c r z y x : V n) :
    tensor ψ (newton (c,r,z,y,x)) = raw ψ x y z r c := by
  rw [tensor,five_prod]
  change power5 ψ (_,_,_,_,_) = _
  rw [show newton (c,r,z,y,x) = unpack (pascal (c,r,z,y,x)) from rfl, pack_un]
  simp only [power5, pascal, raw, mul_assoc]

lemma tilt_newton (c r z y x : V n) :
    tilt 1 (newton (c,r,z,y,x)) = newton (c,r,z,y+c,x+(r+c)) := by
  have h0 : (∑ i, newton (c,r,z,y,x) i) = c := by
    ext j
    rw [five_sum]
    change (unpack (pascal (c,r,z,y,x)) 0 + _) j = _
    simp +decide only [newton, Equiv.ofBijective_apply, unpack, pascal, ↓reduceIte,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (x j + 2 * y j + 2 * z j + r j) * five_zero
  have h1 : (∑ i, i • newton (c,r,z,y,x) i) = -(r+c) := by
    ext j
    rw [five_sum]
    simp +decide only [newton, Equiv.ofBijective_apply, unpack, pascal, ↓reduceIte,
      Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination (2*x j + 6*y j + 7*z j + 4*r j + c j) * five_zero
  funext i
  rw [tilt, h0,h1,one_smul,sub_neg_eq_add]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> ext j <;>
    simp +decide only [newton, Equiv.ofBijective_apply, unpack, pascal, ↓reduceIte,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

lemma trace_flat (ψ : State n) (c r z : V n) :
    (∑ b, ∑ a, (mass ψ (c,r,z,b,a) : ℂ) * phase (score c r a b)) =
      ∑ v, ∑ u, raw ψ u v z r c * conj (raw ψ (u+(r+c)) (v+c) z r c) := by
  apply mul_left_cancel₀ (by norm_num : ((5:ℂ)^n)^2 ≠ 0)
  rw [← double_cross]
  simp only [Finset.mul_sum, score, pair_add', mass, Complex.ofReal_div]
  refine sum_congr rfl (fun b _ => sum_congr rfl (fun a _ => ?_))
  push_cast
  field_simp

theorem shear_trace (ψ : State n) :
    scoreMoment ψ 1 = ∑ x, tensor ψ x * conj (tensor ψ (tilt 1 x)) := by
  rw [← Equiv.sum_comp newton]
  simp only [scoreMoment, law, Words, Fintype.sum_prod_type, first, second,
    one_mul, read_score, trace_flat, tilt_newton, tensor_raw]

#print axioms shear_trace
end Five
