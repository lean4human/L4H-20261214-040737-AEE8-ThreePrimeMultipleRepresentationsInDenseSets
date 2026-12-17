import ClosePrimeSeries

open scoped BigOperators

def closePrimePairs (k : ℕ) : Finset (ℕ × ℕ) :=
  ((dyadicPrimeShell k) ×ˢ (dyadicPrimeShell k)).filter
    (fun pair => pair.1 < pair.2 ∧ pair.2 < 2 * pair.1)

theorem closePrimePairs_mem_log {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (close : q < 2*p) :
    (p,q) ∈ closePrimePairs (Nat.log 2 p) := by
  have low := Nat.pow_log_le_self 2 hp.ne_zero
  have small := Nat.lt_pow_succ_log_self (show 1 < (2:ℕ) by decide) p
  have high : q ≤ 2 ^ (Nat.log 2 p + 2) := by
    have twice := Nat.mul_lt_mul_of_pos_left small (show (0:ℕ) < 2 by decide)
    change 2*p < 2 * (2 : ℕ) ^ (Nat.log 2 p + 1) at twice
    rw [← pow_succ'] at twice
    exact (close.trans twice).le
  have hpMem : p ∈ dyadicPrimeShell (Nat.log 2 p) := by
    simp [dyadicPrimeShell, Nat.mem_primesLE, hp, low, hpq.le.trans high]
  have hqMem : q ∈ dyadicPrimeShell (Nat.log 2 p) := by
    simp [dyadicPrimeShell, Nat.mem_primesLE, hq, low.trans hpq.le, high]
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpMem,hqMem⟩,hpq,close⟩

theorem closePrimePairs_weight_le (k : ℕ) :
    (∑ pq ∈ closePrimePairs k, (1 : ℝ) / ((pq.1 : ℝ) * pq.2)) ≤
      dyadicReciprocalMass k ^ 2 := by
  calc
    _ ≤ ∑ pq ∈ ((dyadicPrimeShell k) ×ˢ (dyadicPrimeShell k)),
          (1 : ℝ) / ((pq.1 : ℝ) * pq.2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro pq _ _
      positivity
    _ = _ := by
      rw [Finset.sum_product, dyadicReciprocalMass, pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp [one_div, mul_inv_rev, mul_comm]

theorem closePrimePairs_shellSum_summable :
    Summable (fun k : ℕ => ∑ pq ∈ closePrimePairs k, (1 : ℝ) / ((pq.1 : ℝ) * pq.2)) := by
  apply dyadicReciprocalMass_sq_summable.of_nonneg_of_le
  · intro k
    positivity
  · exact closePrimePairs_weight_le
