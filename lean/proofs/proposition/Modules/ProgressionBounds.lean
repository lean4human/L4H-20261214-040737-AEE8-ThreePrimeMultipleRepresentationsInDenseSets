import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

open scoped BigOperators

theorem card_of_one_residue_le {s : Finset ℕ} {d n : ℕ}
    (hs : ∀ a ∈ s, a ≤ n) (hm : ∀ a ∈ s, ∀ b ∈ s, a ≡ b [MOD d]) :
    s.card ≤ n / d + 1 := by
  rw [← Finset.card_range (n / d + 1)]
  apply Finset.card_le_card_of_injOn (fun a => a / d)
  · intro a ha
    apply Finset.mem_range.mpr
    have bound : a / d ≤ n / d := Nat.div_le_div_right (hs a ha)
    exact Nat.lt_succ_of_le bound
  · intro a ha b hb same
    change a / d = b / d at same
    have residue : a % d = b % d := hm a ha b hb
    have da := Nat.mod_add_div a d
    have db := Nat.mod_add_div b d
    rw [residue, same] at da
    omega

private theorem multiples_of_linear_mod {W d a b : ℕ}
    (coprime : d.Coprime W) (ha : d ∣ W*a + 1) (hb : d ∣ W*b + 1) :
    a ≡ b [MOD d] := by
  have forward {u v : ℕ} (hu : d ∣ W*u + 1) (hv : d ∣ W*v + 1)
      (le : u ≤ v) : u ≡ v [MOD d] := by
    apply (Nat.modEq_iff_dvd' le).mpr
    apply coprime.dvd_of_dvd_mul_left
    have h := Nat.dvd_sub hv hu
    simpa only [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib] using h
  rcases le_total a b with le | le
  · exact forward ha hb le
  · exact (forward hb ha le).symm

theorem card_linear_multiples_le {s : Finset ℕ} {W d n : ℕ}
    (coprime : d.Coprime W) (hs : ∀ a ∈ s, a ≤ n) :
    (s.filter fun a => d ∣ W*a + 1).card ≤ n/d + 1 := by
  apply card_of_one_residue_le
  · intro a ha
    exact hs a (Finset.mem_filter.mp ha).1
  · intro a ha b hb
    exact multiples_of_linear_mod coprime (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

theorem card_multiples_in_positive_set_le {s : Finset ℕ} {d n : ℕ}
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ n) :
    (s.filter fun a => d ∣ a).card ≤ n/d := by
  rw [← Nat.card_multiples' n d]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨mem, dvd⟩ := Finset.mem_filter.mp ha
  obtain ⟨pos, ub⟩ := hs a mem
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), pos.ne', dvd⟩
