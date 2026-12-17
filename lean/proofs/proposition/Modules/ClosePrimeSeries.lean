import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.PSeries

open scoped BigOperators
open Filter

def dyadicPrimeShell (k : ℕ) : Finset ℕ :=
  (Nat.primesLE (2^(k + 2))).filter (fun p => 2^k ≤ p)

noncomputable def dyadicReciprocalMass (k : ℕ) : ℝ :=
  ∑ p ∈ dyadicPrimeShell k, (1 : ℝ) / p

theorem dyadicReciprocalMass_nonneg (k : ℕ) : 0 ≤ dyadicReciprocalMass k := by
  unfold dyadicReciprocalMass
  positivity

private theorem dyadicReciprocalMass_le_count (k : ℕ) :
    dyadicReciprocalMass k ≤ (Nat.primeCounting (2^(k + 2)) : ℝ) / (2 : ℝ)^k := by
  unfold dyadicReciprocalMass
  calc
    _ ≤ ∑ _p ∈ dyadicPrimeShell k, (1 : ℝ) / (2 : ℝ)^k := by
      apply Finset.sum_le_sum
      intro p hp
      have h : (2 : ℝ)^k ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hp).2
      exact one_div_le_one_div_of_le (by positivity) h
    _ = ((dyadicPrimeShell k).card : ℝ) / (2 : ℝ)^k := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : (dyadicPrimeShell k).card ≤ (Nat.primesLE ((2 : ℕ) ^ (k+2))).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.primesLE_card_eq_primeCounting] at h
      exact_mod_cast h

theorem dyadicReciprocalMass_sq_summable :
    Summable (fun k : ℕ => dyadicReciprocalMass k ^ 2) := by
  let C : ℝ := 4 * (Real.log 4 + 1) / Real.log 2
  have Cpos : 0 < C := by dsimp [C]; positivity
  have grow : Tendsto (fun k : ℕ => (2 : ℝ)^(k + 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 2)
  have eventuallyBound := grow.eventually (Chebyshev.eventually_primeCounting_le
    (show (0 : ℝ) < 1 by norm_num))
  have eventualMass : ∀ᶠ k : ℕ in atTop, dyadicReciprocalMass k ≤ C / ((k : ℝ) + 2) := by
    filter_upwards [eventuallyBound] with k bound
    have powCast : (2 : ℝ)^(k+2) = (((2 : ℕ)^(k+2) : ℕ) : ℝ) := by norm_cast
    have floor : ⌊(2 : ℝ)^(k+2)⌋₊ = (2 : ℕ)^(k+2) := by
      rw [powCast, Nat.floor_natCast]
    rw [floor, Real.log_pow] at bound
    have h := (dyadicReciprocalMass_le_count k).trans
      (div_le_div_of_nonneg_right bound (by positivity))
    have algebra :
        ((Real.log 4 + 1) * (2 : ℝ)^(k+2) / (((k+2 : ℕ) : ℝ) * Real.log 2)) /
          (2 : ℝ)^k = C / ((k : ℝ) + 2) := by
      push_cast
      dsimp [C]
      have logPos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have countPos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have powPos : (0 : ℝ) < (2 : ℝ)^k := by positivity
      rw [pow_add]
      field_simp
      ring
    exact h.trans_eq algebra
  have hg : Summable (fun k : ℕ => C^2 * (1 / (((k + 2 : ℕ) : ℝ)^2))) :=
    ((summable_nat_add_iff 2).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))).mul_left (C^2)
  apply hg.of_norm_bounded_eventually_nat
  filter_upwards [eventualMass] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have squared := pow_le_pow_left₀ (dyadicReciprocalMass_nonneg k) hk 2
  simpa [div_pow, div_eq_mul_inv, mul_pow] using squared
