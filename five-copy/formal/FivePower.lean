import FiveLower

/-! Take the supremum in the fifth-power bound. -/
noncomputable section
namespace Five
variable {n : ℕ}

lemma fidelity_nonneg (ψ : State n) (hn : normalized ψ) : 0 ≤ fidelity ψ :=
  le_csSup ⟨1,fun _ h => overlap_bound ψ hn h⟩ (Set.mem_insert _ _)

theorem fidelity_power (ψ : State n) (hn : normalized ψ) :
    success ψ ≤ 1 - fidelity ψ ^ 5 := by
  have hh : 0 ≤ 1-success ψ := sub_nonneg.mpr (success_le_one ψ hn)
  have h : fidelity ψ ≤ (1-success ψ)^((↑(5:ℕ):ℝ)⁻¹) := by
    apply csSup_le ⟨0, Set.mem_insert _ _⟩
    intro x hx
    rcases hx with hx|⟨g,hg,rfl⟩
    · rw [hx]
      exact Real.rpow_nonneg hh _
    have ha : 0 ≤ ‖ov ψ g‖^2 / energy g :=
      div_nonneg (sq_nonneg _) (energy_nonneg _)
    have hb := Real.rpow_le_rpow (pow_nonneg ha _) (power_bound ψ hn hg)
      (by positivity : 0 ≤ ((↑(5:ℕ):ℝ)⁻¹))
    rwa [Real.pow_rpow_inv_natCast ha (by decide)] at hb
  have h5 := pow_le_pow_left₀ (fidelity_nonneg ψ hn) h 5
  rw [Real.rpow_inv_natCast_pow hh (by decide)] at h5
  linarith

#print axioms fidelity_power
end Five
