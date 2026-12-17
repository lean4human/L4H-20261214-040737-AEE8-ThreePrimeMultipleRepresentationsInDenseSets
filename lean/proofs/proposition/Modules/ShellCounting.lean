import ClosePrimePairs
import ProgressionBounds

open scoped BigOperators
open Filter

abbrev ShellPair := Σ _ : ℕ, ℕ × ℕ

def shellPairsBetween (low high : ℕ) : Finset ShellPair :=
  (Finset.Ico low high).sigma closePrimePairs

noncomputable def shellPairWeight (pair : ShellPair) : ℝ :=
  (1 : ℝ) / ((pair.2.1 : ℝ) * pair.2.2)

noncomputable def shellWeight (k : ℕ) : ℝ :=
  ∑ pq ∈ closePrimePairs k, (1 : ℝ) / ((pq.1 : ℝ) * pq.2)

noncomputable def shellWeightTail (first : ℕ) : ℝ :=
  ∑' i : ℕ, shellWeight (i + first)

theorem shellWeight_nonneg (k : ℕ) : 0 ≤ shellWeight k := by
  unfold shellWeight
  positivity

theorem shellWeightTail_tendsto_zero :
    Tendsto shellWeightTail atTop (nhds 0) :=
  tendsto_sum_nat_add shellWeight

theorem shellPairsBetween_weight_le (low high : ℕ) :
    (∑ pair ∈ shellPairsBetween low high, shellPairWeight pair) ≤ shellWeightTail low := by
  unfold shellPairsBetween shellWeightTail
  rw [Finset.sum_sigma]
  change (∑ k ∈ Finset.Ico low high, shellWeight k) ≤ ∑' i : ℕ, shellWeight (i + low)
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_comm low]
  have hs : Summable (fun i : ℕ => shellWeight (i+low)) :=
    (summable_nat_add_iff low).mpr closePrimePairs_shellSum_summable
  exact hs.sum_le_tsum (Finset.range (high-low)) (fun i _ => shellWeight_nonneg (i+low))

theorem shellPair_bounds {low high : ℕ} {pair : ShellPair}
    (h : pair ∈ shellPairsBetween low high) :
    low ≤ pair.1 ∧ pair.1 < high ∧
      pair.2.1.Prime ∧ pair.2.2.Prime ∧ pair.2.1 < pair.2.2 ∧
      2^pair.1 ≤ pair.2.1 ∧ 2^pair.1 ≤ pair.2.2 := by
  obtain ⟨shell, inside⟩ := Finset.mem_sigma.mp h
  obtain ⟨lower, upper⟩ := Finset.mem_Ico.mp shell
  obtain ⟨both, ordered, _⟩ := Finset.mem_filter.mp inside
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp both
  obtain ⟨pSmall, pLarge⟩ := Finset.mem_filter.mp hp
  obtain ⟨qSmall, qLarge⟩ := Finset.mem_filter.mp hq
  exact ⟨lower, upper, Nat.prime_of_mem_primesLE pSmall, Nat.prime_of_mem_primesLE qSmall,
    ordered, pLarge, qLarge⟩

theorem card_biUnion_le_weighted {α β : Type*} [DecidableEq β] (s : Finset α)
    (sets : α → Finset β) (weight : α → ℝ) (scale error : ℝ)
    (estimate : ∀ a ∈ s, ((sets a).card : ℝ) ≤ scale * weight a + error) :
    ((s.biUnion sets).card : ℝ) ≤ scale * (∑ a ∈ s, weight a) + (s.card : ℝ) * error := by
  calc
    _ ≤ (∑ a ∈ s, ((sets a).card : ℝ)) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ a ∈ s, (scale * weight a + error) := Finset.sum_le_sum estimate
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
