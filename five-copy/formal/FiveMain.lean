import FiveOutcome

/-! The exact amplitudes and probability of the five-copy decoder, as a
single statement. The branch indices are in Words n × K. The coherent
output coordinate is t : K. -/
noncomputable section
namespace Five
variable {n : ℕ}

def born (ψ : State n) : ℝ := ∑ o, ∑ j, ∑ t, outputMass ψ o j t

theorem five_copy (ψ : State n) (hn : normalized ψ) :
    (¬ stabilizer cubic) ∧
    (∀ o j, ∃ z : ℂ, ∀ t, output ψ o j t = z * cubic (single t)) ∧
    (2/5 : ℝ) * (1 - fidelity ψ) ≤ born ψ ∧
    born ψ ≤ 1 - fidelity ψ ^ 5 ∧
    born ψ ≤ 4 * (1 - fidelity ψ) ∧ born ψ ≤ 1 ∧
    (stabilizer ψ → born ψ = 0) := by
  rw [born,output_probability]
  refine ⟨cubic_magic, ?_, fidelity_lower ψ hn, fidelity_power ψ hn, fidelity_slope ψ hn,
    success_le_one ψ hn,
    fun h => stab_reject h⟩
  intro o j
  exact ⟨output ψ o j 0,fun t => (output_vector ψ o j t).trans (mul_comm _ _)⟩

theorem nonzero_example : normalized balanced ∧ born balanced = 3/4 :=
  ⟨balanced_normalized,(output_probability balanced).trans balanced_probability⟩

theorem born_sharp (c : ℝ) (hc : c < 4) :
    ∃ ψ : State 1, normalized ψ ∧ ¬stabilizer ψ ∧ c * (1 - fidelity ψ) < born ψ := by
  obtain ⟨ψ,hn,hm,hs⟩ := sharp_slope c hc
  exact ⟨ψ,hn,hm,by rwa [born,output_probability]⟩

theorem cubic_energy : energy cubic = 5 := by
  rw [energy,← Equiv.sum_comp single, five_sum]
  norm_num [cubic]

theorem fixed_share (ψ : State n) (hn : normalized ψ) (κ : K) (hk : κ ≠ 0) :
    scoreMass ψ (-3*κ) = born ψ / 4 := by
  rw [born,output_probability,prescribed_mass ψ hn κ hk]

#print axioms fixed_share
#print axioms five_copy
#print axioms born_sharp
#print axioms cubic_energy
#print axioms nonzero_example
end Five
