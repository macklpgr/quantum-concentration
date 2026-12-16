import FiveFrame

/-! Transport the shear and its overlap into the product Weyl frame. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

def atom (g : State n) (v : K → Point n) (x : K → V n) :=
  ∏ i, weyl (v i) g (x i)

lemma atom_expand (g : State n) (v : K → Point n) (x : K → V n) :
    atom g v x =
      phase ((∑ i, pair (v i).2 (x i)) - 3 * ∑ i, pair (v i).2 (v i).1) *
        tensor g (fun i => x i - (v i).1) := by
  rw [atom,tensor,Finset.mul_sum,← sum_sub_distrib]
  simp only [weyl,prod_mul_distrib]
  rw [five_sum, five_prod]
  simp only [AddChar.map_add_eq_mul]

lemma tilt_fst (v : K → Point n) (i : K) :
    (tilt 1 v i).1 = tilt 1 (fun j => (v j).1) i := by
  simp only [tilt, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Prod.fst_sum]

lemma tilt_snd (v : K → Point n) (i : K) :
    (tilt 1 v i).2 = tilt 1 (fun j => (v j).2) i := by
  simp only [tilt, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Prod.snd_sum]

lemma atom_tilt {g : State n} (hg : stabilizer g) (v : K → Point n) (x : K → V n) :
    atom g (tilt 1 v) (tilt 1 x) = atom g v x := by
  rw [atom_expand,atom_expand]
  simp only [tilt_fst,tilt_snd,tilt_dot,← tilt_sub]
  exact congrArg (_ * ·) (tilt_stab hg _)

lemma tensor_analysis (g ψ : State n) (v : K → Point n) :
    tensor (analysis5 g ψ) v = ∑ x, conj (atom g v x) * tensor ψ x := by
  simp only [tensor,analysis5,ov,atom,map_prod,← prod_mul_distrib]
  rw [Fintype.prod_sum (fun (i : K) (x : V n) => conj (weyl (v i) g x) * ψ x)]

lemma atom_delta (g : State n) (x y : K → V n) :
    (∑ v, conj (atom g v x) * atom g v y) =
        if x=y then (frameSize g : ℂ)^5 else 0 := by
  simp only [atom,map_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : K) (v : Point n) =>
    conj (weyl v g (x i)) * weyl v g (y i))]
  simp only [frame_delta,prod_ite_zero,mem_univ,forall_const,prod_const,card_univ,
    K,ZMod.card,funext_iff]

theorem frame_trace {g : State n} (hg : stabilizer g) (ψ : State n) :
    (∑ v, tensor (analysis5 g ψ) v * conj (tensor (analysis5 g ψ) (tilt 1 v))) =
      (frameSize g : ℂ)^5 * scoreMoment ψ 1 := by
  have h (v : K → Point n) :
      tensor (analysis5 g ψ) (tilt 1 v) = ∑ x, conj (atom g v x) * tensor ψ (tilt 1 x) := by
    rw [tensor_analysis,← Equiv.sum_comp (tiltEquiv 1)]
    refine sum_congr rfl (fun x _ => ?_)
    change conj (atom g (tilt 1 v) (tilt 1 x)) * _ = _
    rw [atom_tilt hg]
    rfl
  simp_rw [h,tensor_analysis]
  rw [frame_inner _ _ (atom_delta g), shear_trace]

lemma frame_vacuum {g : State n} (hg : stabilizer g) (ψ : State n)
    {L : Finset (Point n)} (he : ∀ u ∈ L, ∃ j, weyl u g = phase j • g)
    (v : K → Point n) (hv : ∀ i, v i ∈ L) :
    tensor (analysis5 g ψ) (tilt 1 v) = tensor (analysis5 g ψ) v := by
  choose j hj using (fun i => he (v i) (hv i))
  have hz (x : K → V n) : atom g v x = (∏ i, phase (j i)) * tensor g x := by
    simp only [atom,hj,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,tensor]
  rw [tensor_analysis,tensor_analysis]
  refine sum_congr rfl (fun x _ => ?_)
  have ht := atom_tilt hg v (tilt (-1) x)
  have hi := tilt_inverse (-1) x
  rw [neg_neg] at hi
  rw [hi,hz,tilt_stab_inv hg] at ht
  rw [ht,hz]

#print axioms frame_trace
#print axioms frame_vacuum
end Five
