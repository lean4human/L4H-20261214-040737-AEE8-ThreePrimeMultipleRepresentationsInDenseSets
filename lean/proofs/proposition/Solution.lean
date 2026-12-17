import Target
import SpacedPrimeBand
import RuzsaCounting

private theorem disproof_of_spacedPrimeBand_positive_upper_density
    (density : ∃ c : ℝ, 0 < c ∧
      ∀ bound : ℕ, ∃ n : ℕ, bound < n ∧ c * n < (spacedPrimeBand n).card) :
    ¬ wishpool_target_prop := by
  intro proposition
  obtain ⟨c, hc, density⟩ := density
  obtain ⟨bound, guarantees⟩ := proposition c hc
  obtain ⟨n, later, many⟩ := density bound
  obtain ⟨m, a₁, a₂, a₃, p₁, p₂, p₃, _, h₁, h₂, h₃, hp₁, hp₂, hp₃, hp₁₂, hp₂₃, e₁, e₂, e₃⟩ :=
    guarantees n later (spacedPrimeBand n) (spacedPrimeBand_subset n) many
  exact spacedPrimeBand_no_triple h₁ h₂ h₃ hp₁ hp₂ hp₃ hp₁₂ hp₂₃ e₁ e₂ e₃

-- Erdős credits the counterexample to I. Ruzsa.
theorem wishpool_disproof : ¬ wishpool_target_prop :=
  disproof_of_spacedPrimeBand_positive_upper_density ruzsaWitness_density
