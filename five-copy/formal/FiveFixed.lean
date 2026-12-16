import FiveTrace

/-! A stabilizer tensor power is pointwise fixed by the shear. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

lemma tensor_norm {X : Type} (f : X → ℂ) (v : K → X) :
    ‖tensor f v‖^2 = ∏ i, ‖f (v i)‖^2 := by
  rw [tensor,norm_prod,prod_pow]

lemma tensor_total {X : Type} [Fintype X] (f : X → ℂ) :
    (∑ v, ‖tensor f v‖^2) = (∑ u, ‖f u‖^2)^5 := by
  simp_rw [tensor_norm]
  rw [← Fintype.prod_sum (fun (_ : K) (u : X) => ‖f u‖^2)]
  simp only [prod_const, card_univ, K, ZMod.card]

lemma stab_trace {g : State n} (hg : stabilizer g) :
    scoreMoment g 1 = ↑(energy g ^ 5) := by
  have hm : (∑ o, mass g o) = energy g ^ 5 := by
    have h (o : Words n) : mass g o = ‖image5 g o‖^2 / ((5:ℝ)^n)^2 := by
      rcases o with ⟨c,r,z,b,a⟩
      rfl
    simp_rw [h]
    rw [← Finset.sum_div, image_energy, mul_div_cancel_left₀ _ (by positivity)]
  rw [← hm, Complex.ofReal_sum]
  refine sum_congr rfl ?_
  rintro ⟨c,r,z,b,a⟩ _
  simp only [first, second, read_score, mass, one_mul]
  by_cases h : fourier phase g c r z a b = 0
  · simp [h]
  simp [rejected hg h]

theorem tilt_stab {g : State n} (hg : stabilizer g) (x : K → V n) :
    tensor g (tilt 1 x) = tensor g x := by
  have he := congrArg Complex.re ((shear_trace g).symm.trans (stab_trace hg))
  simp only [Complex.re_sum, Complex.ofReal_re] at he
  have hnorm : (∑ u, ‖tensor g (tilt 1 u)‖^2) = energy g ^ 5 :=
    (Equiv.sum_comp (tiltEquiv 1) (fun v => ‖tensor g v‖^2)).trans (tensor_total g)
  have hz : (∑ u, ‖tensor g u - tensor g (tilt 1 u)‖^2) = 0 := by
    have hs (z w : ℂ) : ‖z-w‖^2 = ‖z‖^2 + ‖w‖^2 - 2*(z*conj w).re := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    simp_rw [hs]
    rw [sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, hnorm, he, tensor_total]
    unfold energy
    ring
  have hx := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz x (mem_univ _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))).symm

lemma tilt_stab_inv {g : State n} (hg : stabilizer g) (x : K → V n) :
    tensor g (tilt (-1) x) = tensor g x := by
  have h := tilt_stab hg (tilt (-1) x)
  have e := tilt_inverse (-1) x
  rw [neg_neg] at e
  rw [e] at h
  exact h.symm

#print axioms tilt_stab
end Five
