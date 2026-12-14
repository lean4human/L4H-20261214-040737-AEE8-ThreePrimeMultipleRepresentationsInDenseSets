import Mathlib

def wishpool_target_prop : Prop := (
∀ (c : ℝ), 0 < c →
  ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ < n →
    ∀ (A : Finset ℕ), A ⊆ Finset.Ico 1 n →
      c * (n : ℝ) < (A.card : ℝ) →
      ∃ m a₁ a₂ a₃ p₁ p₂ p₃ : ℕ,
        0 < m ∧
        a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧
        Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
        p₁ < p₂ ∧ p₂ < p₃ ∧
        p₁ * a₁ = m ∧ p₂ * a₂ = m ∧ p₃ * a₃ = m
)
