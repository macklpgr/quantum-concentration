import FiveEstimate

/-! The sharp dimension-free upper slope, via a stabilizer Weyl frame. -/
noncomputable section
open scoped ComplexConjugate
namespace Five
open Finset
variable {n : ℕ}

theorem witness_slope (ψ : State n) (hn : normalized ψ) {g : State n} (hg : stabilizer g) :
    5 * (‖ov ψ g‖^2 / energy g) - 4 ≤ (scoreMoment ψ 1).re := by
  obtain ⟨L,hL,he⟩ := hg.2
  let f := analysis5 g ψ
  let e : (K → Point n) ≃ (K → Point n) := tiltEquiv 1
  have hp (v : K → Point n) :
      credit f L v + credit f L (e v) - 2 * transfer f L v (e v) -
        2 * transfer f L (e v) v ≤ 2 * (tensor f v * conj (tensor f (e v))).re := by
    apply local_pair f L v (tilt 1 v)
    · refine ⟨vacuum_tilt hL 1,fun h => ?_⟩
      simpa only [tilt_inverse] using vacuum_tilt hL (-1) h
    · exact frame_vacuum hg ψ he v
    · exact lone_tilt hL 1 (by decide)
    · intro h
      simpa only [tilt_inverse] using lone_tilt hL (-1) (by decide) h
  have hs := sector_estimate f L e hp
  have hm : inMass L f = 5^n * ‖ov ψ g‖^2 := frame_fidelity g ψ L hL he
  have ht : inMass L f + outMass L f = frameSize g :=
    (in_out L f).trans (frame_total g ψ hn)
  have hr : (∑ v, tensor f v * conj (tensor f (e v))) =
      (frameSize g : ℂ)^5 * scoreMoment ψ 1 := frame_trace hg ψ
  rw [ht,hm,hr,← Complex.ofReal_pow,Complex.re_ofReal_mul] at hs
  have hg0 := energy_pos hg.1
  have hf : 0 < frameSize g := mul_pos (by positivity) hg0
  apply le_of_mul_le_mul_left _ (pow_pos hf 5)
  refine le_trans (le_of_eq ?_) hs
  unfold frameSize
  field_simp

theorem fidelity_slope (ψ : State n) (hn : normalized ψ) :
    success ψ ≤ 4 * (1-fidelity ψ) := by
  have h : fidelity ψ ≤ 1 - success ψ / 4 := by
    apply csSup_le ⟨0, Set.mem_insert _ _⟩
    intro x hx
    rcases hx with hx|⟨g,hg,rfl⟩
    · rw [hx]
      linarith [success_le_one ψ hn]
    linarith only [witness_slope ψ hn hg,exact_moment ψ hn]
  linarith only [h]

#print axioms witness_slope
#print axioms fidelity_slope
end Five
