import Target

def spacedPrimeDivisors (a : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → q < 2 * p → p ∣ a → ¬ q ∣ a

noncomputable def spacedPrimeBand (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter (fun a => n < 2 * a ∧ spacedPrimeDivisors a)

theorem spacedPrimeBand_subset (n : ℕ) : spacedPrimeBand n ⊆ Finset.Ico 1 n := by
  classical
  exact Finset.filter_subset _ _

theorem spacedPrimeBand_no_triple {n a₁ a₂ a₃ p₁ p₂ p₃ m : ℕ}
    (a₁mem : a₁ ∈ spacedPrimeBand n) (a₂mem : a₂ ∈ spacedPrimeBand n)
    (a₃mem : a₃ ∈ spacedPrimeBand n)
    (p₁prime : p₁.Prime) (p₂prime : p₂.Prime) (p₃prime : p₃.Prime)
    (p₁p₂ : p₁ < p₂) (p₂p₃ : p₂ < p₃)
    (eq₁ : p₁ * a₁ = m) (eq₂ : p₂ * a₂ = m) (eq₃ : p₃ * a₃ = m) :
    False := by
  classical
  have hi₁ : a₁ < n := (Finset.mem_Ico.mp (spacedPrimeBand_subset n a₁mem)).2
  have half₂ : n < 2 * a₂ := (Finset.mem_filter.mp a₂mem).2.1
  have spacings : spacedPrimeDivisors a₃ := (Finset.mem_filter.mp a₃mem).2.2
  have ratio : p₂ < 2 * p₁ := by
    have scaled := Nat.mul_lt_mul_of_pos_left (hi₁.trans half₂) p₁prime.pos
    rw [eq₁, ← eq₂, ← mul_assoc, mul_comm p₁ 2] at scaled
    exact Nat.lt_of_mul_lt_mul_right scaled
  have divides {p a : ℕ} (prime : p.Prime) (less : p < p₃) (equal : p * a = m) :
      p ∣ a₃ := by
    have hm : p ∣ p₃ * a₃ := by
      rw [eq₃, ← equal]
      exact dvd_mul_right _ _
    refine (prime.dvd_mul.mp hm).resolve_left fun h => ?_
    exact less.ne ((p₃prime.dvd_iff_eq prime.ne_one).mp h).symm
  exact spacings p₁ p₂ p₁prime p₂prime p₁p₂ ratio
    (divides p₁prime (p₁p₂.trans p₂p₃) eq₁) (divides p₂prime p₂p₃ eq₂)
