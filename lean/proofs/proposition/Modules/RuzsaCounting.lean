import ShellCounting
import SpacedPrimeBand

open scoped BigOperators
open Filter

def excludedPrimeProduct (first : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesBelow (2^first), p

private theorem excludedPrimeProduct_pos (first : ℕ) : 0 < excludedPrimeProduct first := by
  unfold excludedPrimeProduct
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primesBelow hp).pos

private theorem prime_coprime_excluded {p first : ℕ} (prime : p.Prime)
    (large : 2^first ≤ p) : p.Coprime (excludedPrimeProduct first) := by
  apply prime.coprime_iff_not_dvd.mpr
  intro divides
  obtain ⟨q, hq, cd⟩ := (prime.prime.dvd_finsetProd_iff _).mp divides
  have equal := ((Nat.prime_of_mem_primesBelow hq).dvd_iff_eq prime.ne_one).mp cd
  have := Nat.lt_of_mem_primesBelow hq
  omega

private theorem prime_large_of_progression {p first k : ℕ} (prime : p.Prime)
    (divides : p ∣ excludedPrimeProduct first * k + 1) : 2^first ≤ p := by
  by_contra! small
  have hmem : p ∈ Nat.primesBelow (2^first) := Nat.mem_primesBelow.mpr ⟨small, prime⟩
  have hd : p ∣ excludedPrimeProduct first := Finset.dvd_prod_of_mem id hmem
  have hMul : p ∣ excludedPrimeProduct first * k := dvd_mul_of_dvd_left hd _
  have hone := Nat.dvd_sub divides hMul
  rw [Nat.add_sub_cancel_left] at hone
  exact prime.not_dvd_one hone

def ruzsaIndices (u : ℕ) : Finset ℕ := Finset.Ico u (2*u)

def ruzsaHeight (W u : ℕ) : ℕ := 2*W*u+1

def ruzsaIndexHit (W u : ℕ) (pair : ShellPair) : Finset ℕ :=
  (ruzsaIndices u).filter (fun k => pair.2.1*pair.2.2 ∣ W*k+1)

private theorem linearEmbedding_injective {W : ℕ} (Wpos : 0 < W) :
    Function.Injective (fun k : ℕ => W*k+1) := by
  intro i j h
  change W * i + 1 = W * j + 1 at h
  apply Nat.eq_of_mul_eq_mul_left Wpos
  omega

private theorem indexBand {W u k : ℕ} (Wpos : 0 < W) (hk : k ∈ ruzsaIndices u) :
    1 ≤ W*k+1 ∧ W*k+1 < ruzsaHeight W u ∧ ruzsaHeight W u < 2*(W*k+1) := by
  obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hk
  have l := Nat.mul_le_mul_left W lo
  have h := Nat.mul_lt_mul_of_pos_left hi Wpos
  dsimp [ruzsaHeight]
  rw [show 2*W*u = W*(2*u) by ring]
  constructor
  · omega
  constructor
  · omega
  · rw [show W*(2*u) = 2*(W*u) by ring]
    omega

theorem ruzsaIndexHit_small {first high u : ℕ} {pair : ShellPair}
    (mem : pair ∈ shellPairsBetween first high) :
    ((ruzsaIndexHit (excludedPrimeProduct first) u pair).card : ℝ) ≤
      2*(u : ℝ)*shellPairWeight pair + 1 := by
  obtain ⟨lo, _, pp, qp, _, pl, ql⟩ := shellPair_bounds mem
  have below : 2^first ≤ 2^pair.1 := Nat.pow_le_pow_right (by decide) lo
  have pc := prime_coprime_excluded pp (below.trans pl)
  have qc := prime_coprime_excluded qp (below.trans ql)
  have both : (pair.2.1 * pair.2.2).Coprime (excludedPrimeProduct first) :=
    Nat.Coprime.mul_left pc qc
  have cardBound :
      (ruzsaIndexHit (excludedPrimeProduct first) u pair).card ≤
        (2*u) / (pair.2.1*pair.2.2) + 1 := by
    apply card_linear_multiples_le both
    intro a ha
    exact (Finset.mem_Ico.mp ha).2.le
  have realBound : ((ruzsaIndexHit (excludedPrimeProduct first) u pair).card : ℝ) ≤
      ((((2*u) / (pair.2.1*pair.2.2) : ℕ)) : ℝ) + 1 := by
    exact_mod_cast cardBound
  refine realBound.trans (add_le_add_left ?_ _)
  rw [shellPairWeight, mul_one_div]
  exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := 2*u) (n := pair.2.1*pair.2.2))

theorem ruzsaIndexHit_large {W u : ℕ} (Wpos : 0 < W) (pair : ShellPair) :
    ((ruzsaIndexHit W u pair).card : ℝ) ≤ (ruzsaHeight W u : ℝ) * shellPairWeight pair := by
  let values := (ruzsaIndexHit W u pair).image (fun k : ℕ => W*k+1)
  have indices : values.card = (ruzsaIndexHit W u pair).card :=
    Finset.card_image_of_injective _ (linearEmbedding_injective Wpos)
  have valsBounds : ∀ a ∈ values, 0 < a ∧ a ≤ ruzsaHeight W u := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨pos, hi, _⟩ := indexBand Wpos (Finset.mem_filter.mp hk).1
    exact ⟨pos, hi.le⟩
  have same : (values.filter (fun a => pair.2.1*pair.2.2 ∣ a)) = values := by
    apply Finset.filter_eq_self.mpr
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hk).2
  have bound := card_multiples_in_positive_set_le (d := pair.2.1*pair.2.2) valsBounds
  rw [same, indices] at bound
  have castBound : ((ruzsaIndexHit W u pair).card : ℝ) ≤
      ((ruzsaHeight W u / (pair.2.1*pair.2.2) : ℕ) : ℝ) := by exact_mod_cast bound
  refine castBound.trans ?_
  rw [shellPairWeight, mul_one_div]
  exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := ruzsaHeight W u) (n := pair.2.1*pair.2.2))

private theorem not_spaced_iff (a : ℕ) :
    ¬ spacedPrimeDivisors a ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2*p ∧ p ∣ a ∧ q ∣ a := by
  unfold spacedPrimeDivisors
  push Not
  rfl

noncomputable def ruzsaBad (first u : ℕ) : Finset ℕ := by
  classical
  exact (ruzsaIndices u).filter (fun k => ¬ spacedPrimeDivisors (excludedPrimeProduct first*k+1))

private theorem ruzsaBad_in_union {first middle u : ℕ} :
    ruzsaBad first u ⊆
      ((shellPairsBetween first middle).biUnion (ruzsaIndexHit (excludedPrimeProduct first) u)) ∪
        ((shellPairsBetween middle (Nat.log 2 (ruzsaHeight (excludedPrimeProduct first) u) + 1)).biUnion
          (ruzsaIndexHit (excludedPrimeProduct first) u)) := by
  classical
  intro k hk
  unfold ruzsaBad at hk
  obtain ⟨inside, bad⟩ := Finset.mem_filter.mp hk
  obtain ⟨p,q,hp,hq,lt,close,pDvd,qDvd⟩ := (not_spaced_iff _).mp bad
  let j := Nat.log 2 p
  have H := indexBand (excludedPrimeProduct_pos first) inside
  have pBound : p ≤ ruzsaHeight (excludedPrimeProduct first) u :=
    (Nat.le_of_dvd H.1 pDvd).trans H.2.1.le
  have jLo : first ≤ j := Nat.le_log_of_pow_le (by decide) (prime_large_of_progression hp pDvd)
  have jHi : j < Nat.log 2 (ruzsaHeight (excludedPrimeProduct first) u) + 1 := by
    have := Nat.log_mono_right (b := 2) pBound
    dsimp [j]
    omega
  have pairMem := closePrimePairs_mem_log hp hq lt close
  have prodDvd : p*q ∣ excludedPrimeProduct first*k+1 :=
    ((Nat.coprime_primes hp hq).mpr lt.ne).mul_dvd_of_dvd_of_dvd pDvd qDvd
  have hit : k ∈ ruzsaIndexHit (excludedPrimeProduct first) u ⟨j,(p,q)⟩ :=
    Finset.mem_filter.mpr ⟨inside, prodDvd⟩
  apply Finset.mem_union.mpr
  by_cases low : j < middle
  · exact Or.inl (Finset.mem_biUnion.mpr
      ⟨⟨j,(p,q)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨jLo,low⟩,pairMem⟩,hit⟩)
  · exact Or.inr (Finset.mem_biUnion.mpr
      ⟨⟨j,(p,q)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt low,jHi⟩,pairMem⟩,hit⟩)

private theorem ruzsaBad_card_le (first middle u : ℕ) :
    ((ruzsaBad first u).card : ℝ) ≤
      2 * (u : ℝ) * shellWeightTail first + (shellPairsBetween first middle).card +
        (ruzsaHeight (excludedPrimeProduct first) u : ℝ) * shellWeightTail middle := by
  let W := excludedPrimeProduct first
  let high := Nat.log 2 (ruzsaHeight W u) + 1
  let smallHits := (shellPairsBetween first middle).biUnion (ruzsaIndexHit W u)
  let largeHits := (shellPairsBetween middle high).biUnion (ruzsaIndexHit W u)
  have subset : ruzsaBad first u ⊆ smallHits ∪ largeHits := ruzsaBad_in_union
  have smallBound : (smallHits.card : ℝ) ≤
      2 * (u : ℝ) * shellWeightTail first + (shellPairsBetween first middle).card := by
    calc
      _ ≤ 2 * (u : ℝ) * (∑ pair ∈ shellPairsBetween first middle, shellPairWeight pair) +
          ((shellPairsBetween first middle).card : ℝ) * 1 :=
        card_biUnion_le_weighted _ _ _ _ _ (fun _ h => ruzsaIndexHit_small h)
      _ ≤ _ := by
        rw [mul_one]
        exact add_le_add_left
          (mul_le_mul_of_nonneg_left (shellPairsBetween_weight_le _ _) (by positivity)) _
  have largeBound : (largeHits.card : ℝ) ≤ (ruzsaHeight W u : ℝ) * shellWeightTail middle := by
    calc
      _ ≤ (ruzsaHeight W u : ℝ) * (∑ pair ∈ shellPairsBetween middle high, shellPairWeight pair) +
          ((shellPairsBetween middle high).card : ℝ) * 0 :=
        card_biUnion_le_weighted _ _ _ _ _ (fun pair _ => by
          simpa using ruzsaIndexHit_large (excludedPrimeProduct_pos first) (u := u) pair)
      _ ≤ _ := by
        rw [mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (shellPairsBetween_weight_le _ _) (by positivity)
  calc
    _ ≤ ((smallHits ∪ largeHits).card : ℝ) := by exact_mod_cast Finset.card_le_card subset
    _ ≤ (smallHits.card : ℝ) + largeHits.card := by exact_mod_cast Finset.card_union_le _ _
    _ ≤ _ := add_le_add smallBound largeBound

private theorem shellWeightTail_eventually_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ start : ℕ, ∀ n ≥ start, shellWeightTail n < ε :=
  eventually_atTop.mp ((tendsto_order.mp shellWeightTail_tendsto_zero).2 ε hε)

theorem ruzsaWitness_density :
    ∃ c : ℝ, 0 < c ∧ ∀ bound : ℕ, ∃ n : ℕ,
      bound < n ∧ c * n < (spacedPrimeBand n).card := by
  obtain ⟨first, firstSmall⟩ :=
    shellWeightTail_eventually_lt (show (0 : ℝ) < 1/16 by norm_num)
  let W := excludedPrimeProduct first
  have Wpos : 0 < W := excludedPrimeProduct_pos first
  let D : ℝ := 2 * (W : ℝ) + 1
  have Dpos : 0 < D := by dsimp [D]; positivity
  obtain ⟨middle, middleSmall⟩ :=
    shellWeightTail_eventually_lt (show 0 < 1 / (8 * D) by positivity)
  refine ⟨1 / (4 * D), by positivity, ?_⟩
  intro bound
  let M := (shellPairsBetween first middle).card
  let u := bound + 4 * M + 1
  have uPos : 0 < u := by dsimp [u]; omega
  let n := ruzsaHeight W u
  have nLater : bound < n := by
    have hu : u < n := by
      have hmul : u ≤ W * u := by simpa using Nat.mul_le_mul_right u Wpos
      dsimp [n, ruzsaHeight]
      rw [mul_assoc]
      omega
    have hbound : bound < u := by dsimp [u]; omega
    exact hbound.trans hu
  have uReal : (0 : ℝ) < (u : ℝ) := by exact_mod_cast uPos
  have uOne : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast uPos
  have nUpper : (n : ℝ) ≤ D * u := by
    dsimp [n, ruzsaHeight, D]
    push_cast
    nlinarith only [uOne]
  have small : 2 * (u : ℝ) * shellWeightTail first ≤ (u : ℝ) / 8 := by
    calc
      _ ≤ 2 * (u : ℝ) * (1/16) :=
        mul_le_mul_of_nonneg_left (firstSmall first le_rfl).le (by positivity)
      _ = _ := by ring
  have middleCard : (M : ℝ) ≤ (u : ℝ) / 4 := by
    have h : 4 * M ≤ u := by dsimp [u]; omega
    have h' : (4 : ℝ) * M ≤ (u : ℝ) := by exact_mod_cast h
    linarith only [h']
  have large : (n : ℝ) * shellWeightTail middle ≤ (u : ℝ) / 8 := by
    calc
      _ ≤ (n : ℝ) * (1 / (8 * D)) :=
        mul_le_mul_of_nonneg_left (middleSmall middle le_rfl).le (by positivity)
      _ ≤ (D * u) * (1 / (8 * D)) :=
        mul_le_mul_of_nonneg_right nUpper (by positivity)
      _ = _ := by field_simp
  have badEstimate : ((ruzsaBad first u).card : ℝ) ≤ (u : ℝ) / 2 := by
    have h := ruzsaBad_card_le first middle u
    change ((ruzsaBad first u).card : ℝ) ≤
      2 * (u : ℝ) * shellWeightTail first + (M : ℝ) + (n : ℝ) * shellWeightTail middle at h
    linarith only [h, small, middleCard, large]
  classical
  let good := (ruzsaIndices u).filter (fun k => spacedPrimeDivisors (W * k + 1))
  have total : good.card + (ruzsaBad first u).card = u := by
    unfold good ruzsaBad
    rw [Finset.card_filter_add_card_filter_not]
    rw [ruzsaIndices, Nat.card_Ico]
    omega
  have goodInBand : good.image (fun k => W * k + 1) ⊆ spacedPrimeBand n := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨inside, spaced⟩ := Finset.mem_filter.mp hk
    obtain ⟨pos, hi, half⟩ := indexBand Wpos inside
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨pos, hi⟩, half, spaced⟩
  have size : good.card ≤ (spacedPrimeBand n).card := by
    rw [← Finset.card_image_of_injective good (linearEmbedding_injective Wpos)]
    exact Finset.card_le_card goodInBand
  have sizeReal : (good.card : ℝ) ≤ (spacedPrimeBand n).card := by exact_mod_cast size
  have totalReal : (good.card : ℝ) + (ruzsaBad first u).card = (u : ℝ) := by exact_mod_cast total
  refine ⟨n, nLater, ?_⟩
  calc
    (1 / (4 * D)) * (n : ℝ) ≤ (1 / (4 * D)) * (D * u) :=
      mul_le_mul_of_nonneg_left nUpper (by positivity)
    _ = (u : ℝ) / 4 := by field_simp
    _ < (spacedPrimeBand n).card := by linarith only [totalReal, badEstimate, sizeReal, uReal]
