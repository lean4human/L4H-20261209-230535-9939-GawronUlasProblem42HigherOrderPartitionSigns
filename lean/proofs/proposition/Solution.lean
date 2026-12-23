import Target


private def A9939 : Set ℕ := {5, 7, 2, 90}

private lemma A9939_pos : ∀ a ∈ A9939, 0 < a := by
  intro a ha
  simp only [A9939, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  omega

private def sumBin (f : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, lo, len => if len = 1 then f lo else 0
  | fuel + 1, lo, len =>
    if len = 0 then 0
    else if len = 1 then f lo
    else sumBin f fuel lo (len / 2) + sumBin f fuel (lo + len / 2) (len - len / 2)

private lemma sumBin_eq_finset_sum (f : ℕ → ℤ) (fuel : ℕ) :
    ∀ lo len : ℕ, len ≤ 2 ^ fuel → sumBin f fuel lo len = ∑ i ∈ Finset.range len, f (lo + i) := by
  induction fuel with
  | zero =>
    intro lo len hlen
    have hle : len ≤ 1 := by simpa using hlen
    interval_cases len <;> simp [sumBin]
  | succ fuel ih =>
    intro lo len hlen
    unfold sumBin
    split_ifs with h0 h1
    · subst h0; simp
    · subst h1; simp
    · have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hhalf : len / 2 ≤ 2 ^ fuel := by omega
      have hrem : len - len / 2 ≤ 2 ^ fuel := by omega
      rw [ih lo (len / 2) hhalf, ih (lo + len / 2) (len - len / 2) hrem]
      have hlen_eq : len = len / 2 + (len - len / 2) := by omega
      conv_rhs => rw [hlen_eq, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_assoc]

private def allBin (P : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else if len = 1 then P lo else false
  | fuel + 1, lo, len =>
    if len = 0 then true
    else if len = 1 then P lo
    else allBin P fuel lo (len / 2) && allBin P fuel (lo + len / 2) (len - len / 2)

private lemma allBin_eq_true (P : ℕ → Bool) (fuel : ℕ) :
    ∀ lo len : ℕ, len ≤ 2 ^ fuel → allBin P fuel lo len = true → ∀ i < len, P (lo + i) = true := by
  induction fuel with
  | zero =>
    intro lo len hlen h i hi
    have hle : len ≤ 1 := by simpa using hlen
    interval_cases len
    · omega
    · have hi0 : i = 0 := by omega
      subst hi0
      simpa [allBin] using h
  | succ fuel ih =>
    intro lo len hlen h i hi
    unfold allBin at h
    split_ifs at h with h0 h1
    · omega
    · have hi0 : i = 0 := by omega
      subst hi0
      simpa using h
    · rw [Bool.and_eq_true] at h
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hhalf : len / 2 ≤ 2 ^ fuel := by omega
      have hrem : len - len / 2 ≤ 2 ^ fuel := by omega
      by_cases hlt : i < len / 2
      · exact ih lo (len / 2) hhalf h.1 i hlt
      · have hsub := ih (lo + len / 2) (len - len / 2) hrem h.2 (i - len / 2) (by omega)
        have heq : lo + len / 2 + (i - len / 2) = lo + i := by omega
        rwa [heq] at hsub

private def g0 (m : ℕ) : ℤ :=
  ∑ u1 ∈ Finset.range (m / 5 + 1), if (m - 5 * u1) % 7 = 0 then (1 : ℤ) else 0

private def g1 (m : ℕ) : ℤ :=
  ∑ u1 ∈ Finset.range (m / 5 + 1),
    if (m - 5 * u1) % 7 = 0 then ((u1 + (m - 5 * u1) / 7 : ℕ) : ℤ) else 0

private def G0 (m : ℕ) : ℤ :=
  ∑ v1 ∈ Finset.range (m / 2 + 1), (-1 : ℤ) ^ v1 * g0 (m - 2 * v1)

private def G1 (m : ℕ) : ℤ :=
  ∑ v1 ∈ Finset.range (m / 2 + 1),
    (-1 : ℤ) ^ v1 * ((v1 : ℤ) * g0 (m - 2 * v1) + g1 (m - 2 * v1))

private def F0 (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n / 90 + 1), (-1 : ℤ) ^ j * G0 (n - 90 * j)

private def F1 (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n / 90 + 1),
    (-1 : ℤ) ^ j * ((j : ℤ) * G0 (n - 90 * j) + G1 (n - 90 * j))

private def g0Small (r : ℕ) : ℤ :=
  if r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 16 ∨ r = 18 ∨ r = 23
  then 0 else 1

private def g0C (m : ℕ) : ℤ :=
  ((m / 35 : ℕ) : ℤ) + g0Small (m % 35)

private def g1Small (m : ℕ) : ℤ :=
  sumBin (fun u1 => if (m - 5 * u1) % 7 = 0 then ((u1 + (m - 5 * u1) / 7 : ℕ) : ℤ) else 0)
    4 0 (m / 5 + 1)

private def g1C (m : ℕ) : ℤ :=
  g1Small (m % 35) + ((m / 35 : ℕ) : ℤ) * (g1Small (m % 35 + 35) - g1Small (m % 35)) +
    6 * ((m / 35 : ℕ) : ℤ) * (((m / 35 : ℕ) : ℤ) - 1)

private def G0C (m : ℕ) : ℤ :=
  sumBin (fun v1 => (if v1 % 2 = 0 then (1 : ℤ) else -1) * g0C (m - 2 * v1)) 8 0 (m / 2 + 1)

private def G1C (m : ℕ) : ℤ :=
  sumBin (fun v1 =>
    (if v1 % 2 = 0 then (1 : ℤ) else -1) * ((v1 : ℤ) * g0C (m - 2 * v1) + g1C (m - 2 * v1)))
    8 0 (m / 2 + 1)

private lemma neg_one_pow_eq_mod2 (k : ℕ) :
    (-1 : ℤ) ^ k = if k % 2 = 0 then (1 : ℤ) else -1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : (m + m) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    rw [← two_mul, pow_mul]
    norm_num
  · have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte]
    rw [pow_add, pow_mul]
    norm_num

-- (g0C_eq, g1C_eq, G0C_eq, G1C_eq moved below g0_add_35 and g1_step35_diff)

private lemma sum_range_split (a b : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (a + b), f i =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range b, f (a + i) := by
  rw [Finset.sum_range_add]

private lemma g0_add_35 (m : ℕ) : g0 (m + 35) = g0 m + 1 := by
  unfold g0
  have hdiv : (m + 35) / 5 + 1 = 7 + (m / 5 + 1) := by omega
  rw [hdiv, sum_range_split]
  have htail :
      (∑ i ∈ Finset.range (m / 5 + 1),
        if (m + 35 - 5 * (7 + i)) % 7 = 0 then (1 : ℤ) else 0) =
      ∑ u1 ∈ Finset.range (m / 5 + 1),
        if (m - 5 * u1) % 7 = 0 then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : m + 35 - 5 * (7 + i) = m - 5 * i := by omega
    rw [heq]
  rw [htail, add_comm]
  congr 1
  have hhead :
      (∑ i ∈ Finset.range 7, if (m + 35 - 5 * i) % 7 = 0 then (1 : ℤ) else 0) =
      (∑ i ∈ Finset.range 7, if (m % 7 + 35 - 5 * i) % 7 = 0 then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < 7 := Finset.mem_range.mp hi
    have hmod : (m + 35 - 5 * i) % 7 = (m % 7 + 35 - 5 * i) % 7 := by omega
    rw [hmod]
  rw [hhead]
  have hlt : m % 7 < 7 := Nat.mod_lt m (by omega)
  generalize m % 7 = r at hlt
  interval_cases r <;> decide

private lemma g0_add_70 (m : ℕ) : g0 (m + 70) = g0 m + 2 := by
  have h1 := g0_add_35 (m + 35)
  have h2 := g0_add_35 m
  have heq : m + 35 + 35 = m + 70 := by omega
  rw [heq] at h1
  omega

private lemma g1_step35_diff (m : ℕ) :
    g1 (m + 70) - 2 * g1 (m + 35) + g1 m = 12 := by
  have hstep : ∀ x : ℕ,
      g1 (x + 35) - g1 x = 7 * g0 x +
        ∑ i ∈ Finset.range 7,
          if (x + 35 - 5 * i) % 7 = 0 then ((i + (x + 35 - 5 * i) / 7 : ℕ) : ℤ) else 0 := by
    intro x
    unfold g1 g0
    have hdiv : (x + 35) / 5 + 1 = 7 + (x / 5 + 1) := by omega
    rw [hdiv, sum_range_split]
    have htail :
        (∑ i ∈ Finset.range (x / 5 + 1),
          if (x + 35 - 5 * (7 + i)) % 7 = 0
          then (((7 + i) + (x + 35 - 5 * (7 + i)) / 7 : ℕ) : ℤ) else 0) =
        7 * (∑ u1 ∈ Finset.range (x / 5 + 1), if (x - 5 * u1) % 7 = 0 then (1 : ℤ) else 0) +
        (∑ u1 ∈ Finset.range (x / 5 + 1),
          if (x - 5 * u1) % 7 = 0 then ((u1 + (x - 5 * u1) / 7 : ℕ) : ℤ) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : x + 35 - 5 * (7 + i) = x - 5 * i := by omega
      rw [heq]
      split_ifs
      · push_cast; ring
      · ring
    rw [htail]
    ring
  have h1 := hstep (m + 35)
  have h2 := hstep m
  have heq : m + 35 + 35 = m + 70 := by omega
  rw [heq] at h1
  have hhead_diff :
      (∑ i ∈ Finset.range 7,
        if (m + 70 - 5 * i) % 7 = 0 then ((i + (m + 70 - 5 * i) / 7 : ℕ) : ℤ) else 0) -
      (∑ i ∈ Finset.range 7,
        if (m + 35 - 5 * i) % 7 = 0 then ((i + (m + 35 - 5 * i) / 7 : ℕ) : ℤ) else 0) = 5 := by
    rw [← Finset.sum_sub_distrib]
    have hcongr :
        (∑ i ∈ Finset.range 7,
          ((if (m + 70 - 5 * i) % 7 = 0 then ((i + (m + 70 - 5 * i) / 7 : ℕ) : ℤ) else 0) -
           (if (m + 35 - 5 * i) % 7 = 0 then ((i + (m + 35 - 5 * i) / 7 : ℕ) : ℤ) else 0))) =
        ∑ i ∈ Finset.range 7,
          if (m % 7 + 35 - 5 * i) % 7 = 0 then (5 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < 7 := Finset.mem_range.mp hi
      have hm1 : (m + 70 - 5 * i) % 7 = (m % 7 + 35 - 5 * i) % 7 := by omega
      have hm2 : (m + 35 - 5 * i) % 7 = (m % 7 + 35 - 5 * i) % 7 := by omega
      have hd : (m + 70 - 5 * i) / 7 = (m + 35 - 5 * i) / 7 + 5 := by omega
      rw [hm1, hm2, hd]
      split_ifs
      · push_cast; ring
      · ring
    rw [hcongr]
    have hlt : m % 7 < 7 := Nat.mod_lt m (by omega)
    generalize m % 7 = r at hlt
    interval_cases r <;> decide
  have hg0 := g0_add_35 m
  linarith

private lemma g0_mod35 (m : ℕ) : g0 m = ((m / 35 : ℕ) : ℤ) + g0 (m % 35) := by
  have h : ∀ q r : ℕ, g0 (r + 35 * q) = (q : ℤ) + g0 r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : r + 35 * (q + 1) = (r + 35 * q) + 35 := by omega
      rw [heq, g0_add_35, ih]
      push_cast
      ring
  have hdiv : m = m % 35 + 35 * (m / 35) := by omega
  conv_lhs => rw [hdiv]
  rw [h]

private lemma g0Small_eq (r : ℕ) (hr : r < 35) : g0Small r = g0 r := by
  interval_cases r <;> decide

private lemma g0C_eq (m : ℕ) : g0C m = g0 m := by
  unfold g0C
  rw [g0Small_eq (m % 35) (Nat.mod_lt m (by omega)), ← g0_mod35]

private lemma g1_mod35 (m : ℕ) :
    g1 m = g1 (m % 35) + ((m / 35 : ℕ) : ℤ) * (g1 (m % 35 + 35) - g1 (m % 35)) +
      6 * ((m / 35 : ℕ) : ℤ) * (((m / 35 : ℕ) : ℤ) - 1) := by
  have h : ∀ q r : ℕ,
      g1 (r + 35 * q) = g1 r + (q : ℤ) * (g1 (r + 35) - g1 r) +
        6 * (q : ℤ) * ((q : ℤ) - 1) := by
    intro q r
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      match q with
      | 0 => simp
      | 1 => simp
      | q + 2 =>
        have h1 := ih q (by omega)
        have h2 := ih (q + 1) (by omega)
        have hs := g1_step35_diff (r + 35 * q)
        have e1 : r + 35 * q + 70 = r + 35 * (q + 2) := by omega
        have e2 : r + 35 * q + 35 = r + 35 * (q + 1) := by omega
        rw [e1, e2] at hs
        rw [h1, h2] at hs
        push_cast at hs ⊢
        linarith
  have hdiv : m = m % 35 + 35 * (m / 35) := by omega
  conv_lhs => rw [hdiv]
  rw [h]

private lemma g1Small_eq (m : ℕ) (hm : m < 75) : g1Small m = g1 m := by
  unfold g1Small g1
  rw [sumBin_eq_finset_sum _ 4 0 (m / 5 + 1) (by omega)]
  simp

private lemma g1C_eq (m : ℕ) : g1C m = g1 m := by
  unfold g1C
  rw [g1Small_eq (m % 35) (by omega), g1Small_eq (m % 35 + 35) (by omega), ← g1_mod35]

private lemma G0C_eq (m : ℕ) (hm : m < 300) : G0C m = G0 m := by
  unfold G0C G0
  rw [sumBin_eq_finset_sum _ 8 0 (m / 2 + 1) (by omega)]
  refine Finset.sum_congr rfl fun v1 _ => ?_
  simp only [zero_add]
  rw [neg_one_pow_eq_mod2, g0C_eq]

private lemma G1C_eq (m : ℕ) (hm : m < 300) : G1C m = G1 m := by
  unfold G1C G1
  rw [sumBin_eq_finset_sum _ 8 0 (m / 2 + 1) (by omega)]
  refine Finset.sum_congr rfl fun v1 _ => ?_
  simp only [zero_add]
  rw [neg_one_pow_eq_mod2, g0C_eq, g1C_eq]

private lemma g1_diff_140_step (x : ℕ) :
    (g1 (x + 210) - g1 (x + 70)) - (g1 (x + 140) - g1 x) = 96 := by
  have h2 := g1_step35_diff x
  have h3 := g1_step35_diff (x + 35)
  have h4 := g1_step35_diff (x + 70)
  have h5 := g1_step35_diff (x + 105)
  have h6 := g1_step35_diff (x + 140)
  have e1 : x + 35 + 70 = x + 105 := by omega
  have e2 : x + 35 + 35 = x + 70 := by omega
  have e3 : x + 70 + 70 = x + 140 := by omega
  have e4 : x + 70 + 35 = x + 105 := by omega
  have e5 : x + 105 + 70 = x + 175 := by omega
  have e6 : x + 105 + 35 = x + 140 := by omega
  have e7 : x + 140 + 70 = x + 210 := by omega
  have e8 : x + 140 + 35 = x + 175 := by omega
  rw [e1, e2] at h3
  rw [e3, e4] at h4
  rw [e5, e6] at h5
  rw [e7, e8] at h6
  linarith

private lemma G0_add_140 (m : ℕ) : G0 (m + 140) = G0 m + 2 := by
  unfold G0
  have hdiv : (m + 140) / 2 + 1 = 70 + (m / 2 + 1) := by omega
  rw [hdiv, sum_range_split]
  have htail :
      (∑ i ∈ Finset.range (m / 2 + 1),
        (-1 : ℤ) ^ (70 + i) * g0 (m + 140 - 2 * (70 + i))) =
      ∑ v1 ∈ Finset.range (m / 2 + 1), (-1 : ℤ) ^ v1 * g0 (m - 2 * v1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : m + 140 - 2 * (70 + i) = m - 2 * i := by omega
    have hpow : (-1 : ℤ) ^ (70 + i) = (-1 : ℤ) ^ i := by
      rw [pow_add]
      norm_num
    rw [heq, hpow]
  rw [htail, add_comm]
  congr 1
  have h70 : (70 : ℕ) = 35 + 35 := by omega
  rw [h70, sum_range_split, ← Finset.sum_add_distrib]
  have hsum :
      (∑ i ∈ Finset.range 35,
        ((-1 : ℤ) ^ i * g0 (m + 140 - 2 * i) +
         (-1 : ℤ) ^ (35 + i) * g0 (m + 140 - 2 * (35 + i)))) =
      ∑ i ∈ Finset.range 35, (-1 : ℤ) ^ i * 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < 35 := Finset.mem_range.mp hi
    have hpow : (-1 : ℤ) ^ (35 + i) = -((-1 : ℤ) ^ i) := by
      rw [pow_add]
      norm_num
    have heq : m + 140 - 2 * i = (m + 140 - 2 * (35 + i)) + 70 := by omega
    rw [hpow, heq, g0_add_70]
    ring
  rw [hsum]
  decide

private lemma G1_step140_diff (m : ℕ) :
    G1 (m + 280) - 2 * G1 (m + 140) + G1 m = 96 := by
  have hstep : ∀ x : ℕ,
      G1 (x + 140) - G1 x = 70 * G0 x +
        ∑ i ∈ Finset.range 35,
          (-1 : ℤ) ^ i *
            ((i : ℤ) * g0 (x + 140 - 2 * i) + g1 (x + 140 - 2 * i) -
             ((35 + i : ℕ) : ℤ) * g0 (x + 70 - 2 * i) - g1 (x + 70 - 2 * i)) := by
    intro x
    unfold G1 G0
    have hdiv : (x + 140) / 2 + 1 = 70 + (x / 2 + 1) := by omega
    rw [hdiv, sum_range_split]
    have htail :
        (∑ i ∈ Finset.range (x / 2 + 1),
          (-1 : ℤ) ^ (70 + i) *
            (((70 + i : ℕ) : ℤ) * g0 (x + 140 - 2 * (70 + i)) +
              g1 (x + 140 - 2 * (70 + i)))) =
        70 * (∑ v1 ∈ Finset.range (x / 2 + 1), (-1 : ℤ) ^ v1 * g0 (x - 2 * v1)) +
        (∑ v1 ∈ Finset.range (x / 2 + 1),
          (-1 : ℤ) ^ v1 * ((v1 : ℤ) * g0 (x - 2 * v1) + g1 (x - 2 * v1))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : x + 140 - 2 * (70 + i) = x - 2 * i := by omega
      have hpow : (-1 : ℤ) ^ (70 + i) = (-1 : ℤ) ^ i := by
        rw [pow_add]
        norm_num
      rw [heq, hpow]
      push_cast
      ring
    rw [htail]
    have h70 : (70 : ℕ) = 35 + 35 := by omega
    rw [h70, sum_range_split, ← Finset.sum_add_distrib]
    have hhead :
        (∑ i ∈ Finset.range 35,
          ((-1 : ℤ) ^ i * ((i : ℤ) * g0 (x + 140 - 2 * i) + g1 (x + 140 - 2 * i)) +
           (-1 : ℤ) ^ (35 + i) *
             (((35 + i : ℕ) : ℤ) * g0 (x + 140 - 2 * (35 + i)) +
               g1 (x + 140 - 2 * (35 + i))))) =
        ∑ i ∈ Finset.range 35,
          (-1 : ℤ) ^ i *
            ((i : ℤ) * g0 (x + 140 - 2 * i) + g1 (x + 140 - 2 * i) -
             ((35 + i : ℕ) : ℤ) * g0 (x + 70 - 2 * i) - g1 (x + 70 - 2 * i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < 35 := Finset.mem_range.mp hi
      have hpow : (-1 : ℤ) ^ (35 + i) = -((-1 : ℤ) ^ i) := by
        rw [pow_add]
        norm_num
      have heq : x + 140 - 2 * (35 + i) = x + 70 - 2 * i := by omega
      rw [hpow, heq]
      ring
    rw [hhead]
    ring
  have h1 := hstep (m + 140)
  have h2 := hstep m
  have heq : m + 140 + 140 = m + 280 := by omega
  rw [heq] at h1
  have hdiff :
      (∑ i ∈ Finset.range 35,
        (-1 : ℤ) ^ i *
          ((i : ℤ) * g0 (m + 280 - 2 * i) + g1 (m + 280 - 2 * i) -
           ((35 + i : ℕ) : ℤ) * g0 (m + 210 - 2 * i) - g1 (m + 210 - 2 * i))) -
      (∑ i ∈ Finset.range 35,
        (-1 : ℤ) ^ i *
          ((i : ℤ) * g0 (m + 140 - 2 * i) + g1 (m + 140 - 2 * i) -
           ((35 + i : ℕ) : ℤ) * g0 (m + 70 - 2 * i) - g1 (m + 70 - 2 * i))) = -44 := by
    rw [← Finset.sum_sub_distrib]
    have hcongr :
        (∑ i ∈ Finset.range 35,
          ((-1 : ℤ) ^ i *
            ((i : ℤ) * g0 (m + 280 - 2 * i) + g1 (m + 280 - 2 * i) -
             ((35 + i : ℕ) : ℤ) * g0 (m + 210 - 2 * i) - g1 (m + 210 - 2 * i)) -
           (-1 : ℤ) ^ i *
            ((i : ℤ) * g0 (m + 140 - 2 * i) + g1 (m + 140 - 2 * i) -
             ((35 + i : ℕ) : ℤ) * g0 (m + 70 - 2 * i) - g1 (m + 70 - 2 * i)))) =
        ∑ i ∈ Finset.range 35, (-1 : ℤ) ^ i * (-44) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < 35 := Finset.mem_range.mp hi
      set y := m + 70 - 2 * i
      have e1 : m + 140 - 2 * i = y + 70 := by omega
      have e2 : m + 210 - 2 * i = y + 140 := by omega
      have e3 : m + 280 - 2 * i = y + 210 := by omega
      rw [e1, e2, e3]
      have hg0a : g0 (y + 210) - g0 (y + 70) = 4 := by
        have a1 := g0_add_70 (y + 140)
        have a2 := g0_add_70 (y + 70)
        have ea : y + 140 + 70 = y + 210 := by omega
        have eb : y + 70 + 70 = y + 140 := by omega
        rw [ea] at a1
        rw [eb] at a2
        omega
      have hg0b : g0 (y + 140) - g0 y = 4 := by
        have a1 := g0_add_70 (y + 70)
        have a2 := g0_add_70 y
        have eb : y + 70 + 70 = y + 140 := by omega
        rw [eb] at a1
        omega
      have hg1 := g1_diff_140_step y
      have hcast : ((35 + i : ℕ) : ℤ) = (35 : ℤ) + (i : ℤ) := by push_cast; ring
      rw [hcast]
      have hlin :
          ((i : ℤ) * g0 (y + 210) + g1 (y + 210) -
            (35 + (i : ℤ)) * g0 (y + 140) - g1 (y + 140)) -
          ((i : ℤ) * g0 (y + 70) + g1 (y + 70) -
            (35 + (i : ℤ)) * g0 y - g1 y) = -44 := by
        have t1 : (i : ℤ) * (g0 (y + 210) - g0 (y + 70)) = (i : ℤ) * 4 := by rw [hg0a]
        have t2 : (35 + (i : ℤ)) * (g0 (y + 140) - g0 y) = (35 + (i : ℤ)) * 4 := by rw [hg0b]
        linarith
      calc
        (-1 : ℤ) ^ i * ((i : ℤ) * g0 (y + 210) + g1 (y + 210) -
            (35 + (i : ℤ)) * g0 (y + 140) - g1 (y + 140)) -
          (-1 : ℤ) ^ i * ((i : ℤ) * g0 (y + 70) + g1 (y + 70) -
            (35 + (i : ℤ)) * g0 y - g1 y)
            = (-1 : ℤ) ^ i * (((i : ℤ) * g0 (y + 210) + g1 (y + 210) -
                (35 + (i : ℤ)) * g0 (y + 140) - g1 (y + 140)) -
              ((i : ℤ) * g0 (y + 70) + g1 (y + 70) -
                (35 + (i : ℤ)) * g0 y - g1 y)) := by ring
        _ = (-1 : ℤ) ^ i * (-44) := by rw [hlin]
    rw [hcongr]
    decide
  have hG0 := G0_add_140 m
  have e210 : m + 140 + 70 = m + 210 := by omega
  rw [e210] at h1
  linarith

private lemma G0_mod (m : ℕ) : G0 m = 2 * ((m / 140 : ℕ) : ℤ) + G0 (m % 140) := by
  have h : ∀ q r : ℕ, G0 (r + 140 * q) = 2 * (q : ℤ) + G0 r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : r + 140 * (q + 1) = (r + 140 * q) + 140 := by omega
      rw [heq, G0_add_140, ih]
      push_cast
      ring
  have hdiv : m = m % 140 + 140 * (m / 140) := by omega
  conv_lhs => rw [hdiv]
  rw [h]

private lemma G1_mod (m : ℕ) :
    G1 m = G1 (m % 140) + ((m / 140 : ℕ) : ℤ) * (G1 (m % 140 + 140) - G1 (m % 140)) +
      48 * ((m / 140 : ℕ) : ℤ) * (((m / 140 : ℕ) : ℤ) - 1) := by
  have h : ∀ q r : ℕ,
      G1 (r + 140 * q) = G1 r + (q : ℤ) * (G1 (r + 140) - G1 r) +
        48 * (q : ℤ) * ((q : ℤ) - 1) := by
    intro q r
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      match q with
      | 0 => simp
      | 1 => simp
      | q + 2 =>
        have h1 := ih q (by omega)
        have h2 := ih (q + 1) (by omega)
        have hs := G1_step140_diff (r + 140 * q)
        have e1 : r + 140 * q + 280 = r + 140 * (q + 2) := by omega
        have e2 : r + 140 * q + 140 = r + 140 * (q + 1) := by omega
        rw [e1, e2] at hs
        rw [h1, h2] at hs
        push_cast at hs ⊢
        linarith
  have hdiv : m = m % 140 + 140 * (m / 140) := by omega
  conv_lhs => rw [hdiv]
  rw [h]

private def G0Fast (m : ℕ) : ℤ :=
  2 * ((m / 140 : ℕ) : ℤ) + G0C (m % 140)

private def G1Fast (m : ℕ) : ℤ :=
  G1C (m % 140) + ((m / 140 : ℕ) : ℤ) * (G1C (m % 140 + 140) - G1C (m % 140)) +
    48 * ((m / 140 : ℕ) : ℤ) * (((m / 140 : ℕ) : ℤ) - 1)

private lemma G0Fast_eq (m : ℕ) : G0Fast m = G0 m := by
  unfold G0Fast
  rw [G0C_eq _ (by omega), ← G0_mod]

private lemma G1Fast_eq (m : ℕ) : G1Fast m = G1 m := by
  unfold G1Fast
  rw [G1C_eq (m % 140) (by omega), G1C_eq (m % 140 + 140) (by omega), ← G1_mod]

private lemma F0_add_1260 (n : ℕ) :
    F0 (n + 1260) - F0 n =
      ∑ j ∈ Finset.range 14, (-1 : ℤ) ^ j * G0 (n + 1260 - 90 * j) := by
  unfold F0
  have hdiv : (n + 1260) / 90 + 1 = 14 + (n / 90 + 1) := by omega
  rw [hdiv, sum_range_split]
  have htail :
      (∑ i ∈ Finset.range (n / 90 + 1),
        (-1 : ℤ) ^ (14 + i) * G0 (n + 1260 - 90 * (14 + i))) =
      ∑ j ∈ Finset.range (n / 90 + 1), (-1 : ℤ) ^ j * G0 (n - 90 * j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : n + 1260 - 90 * (14 + i) = n - 90 * i := by omega
    have hpow : (-1 : ℤ) ^ (14 + i) = (-1 : ℤ) ^ i := by
      rw [pow_add]
      norm_num
    rw [heq, hpow]
  rw [htail]
  ring

private lemma F0_diff_140 (n : ℕ) :
    (F0 (n + 140 + 1260) - F0 (n + 140)) = (F0 (n + 1260) - F0 n) := by
  rw [F0_add_1260, F0_add_1260]
  have hcongr :
      (∑ j ∈ Finset.range 14, (-1 : ℤ) ^ j * G0 (n + 140 + 1260 - 90 * j)) =
      (∑ j ∈ Finset.range 14, (-1 : ℤ) ^ j * G0 (n + 1260 - 90 * j)) +
      (∑ j ∈ Finset.range 14, (-1 : ℤ) ^ j * 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < 14 := Finset.mem_range.mp hj
    have heq : n + 140 + 1260 - 90 * j = (n + 1260 - 90 * j) + 140 := by omega
    rw [heq, G0_add_140]
    ring
  rw [hcongr]
  have hzero : (∑ j ∈ Finset.range 14, (-1 : ℤ) ^ j * 2) = 0 := by decide
  rw [hzero, add_zero]

private def delta0Fast (r : ℕ) : ℤ :=
  sumBin (fun j => (if j % 2 = 0 then (1 : ℤ) else -1) * G0Fast (r + 1260 - 90 * j)) 4 0 14

private lemma delta0Fast_ge_two_0 :
    allBin (fun r => decide (2 ≤ delta0Fast r)) 6 0 35 = true := by decide
private lemma delta0Fast_ge_two_1 :
    allBin (fun r => decide (2 ≤ delta0Fast r)) 6 35 35 = true := by decide
private lemma delta0Fast_ge_two_2 :
    allBin (fun r => decide (2 ≤ delta0Fast r)) 6 70 35 = true := by decide
private lemma delta0Fast_ge_two_3 :
    allBin (fun r => decide (2 ≤ delta0Fast r)) 6 105 35 = true := by decide

private lemma delta0Fast_ge_two (r : ℕ) (hr : r < 140) : 2 ≤ delta0Fast r := by
  by_cases h1 : r < 35
  · have h := allBin_eq_true (fun r => decide (2 ≤ delta0Fast r)) 6 0 35 (by omega)
      delta0Fast_ge_two_0 r h1
    simpa using h
  · by_cases h2 : r < 70
    · have h := allBin_eq_true (fun r => decide (2 ≤ delta0Fast r)) 6 35 35 (by omega)
        delta0Fast_ge_two_1 (r - 35) (by omega)
      have heq : 35 + (r - 35) = r := by omega
      rw [heq] at h
      simpa using h
    · by_cases h3 : r < 105
      · have h := allBin_eq_true (fun r => decide (2 ≤ delta0Fast r)) 6 70 35 (by omega)
          delta0Fast_ge_two_2 (r - 70) (by omega)
        have heq : 70 + (r - 70) = r := by omega
        rw [heq] at h
        simpa using h
      · have h := allBin_eq_true (fun r => decide (2 ≤ delta0Fast r)) 6 105 35 (by omega)
          delta0Fast_ge_two_3 (r - 105) (by omega)
        have heq : 105 + (r - 105) = r := by omega
        rw [heq] at h
        simpa using h

private lemma F0_step_ge_two (n : ℕ) : 2 ≤ F0 (n + 1260) - F0 n := by
  have hper : ∀ q r : ℕ, F0 (r + 140 * q + 1260) - F0 (r + 140 * q) = F0 (r + 1260) - F0 r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : r + 140 * (q + 1) = (r + 140 * q) + 140 := by omega
      rw [heq, F0_diff_140, ih]
  have hdiv : n = n % 140 + 140 * (n / 140) := by omega
  have hr : F0 (n + 1260) - F0 n = F0 (n % 140 + 1260) - F0 (n % 140) := by
    conv_lhs => rw [hdiv]
    exact hper (n / 140) (n % 140)
  rw [hr, F0_add_1260]
  have hfast : (∑ j ∈ Finset.range 14, (-1 : ℤ) ^ j * G0 (n % 140 + 1260 - 90 * j)) =
      delta0Fast (n % 140) := by
    unfold delta0Fast
    rw [sumBin_eq_finset_sum _ 4 0 14 (by omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zero_add]
    rw [neg_one_pow_eq_mod2, G0Fast_eq]
  rw [hfast]
  exact delta0Fast_ge_two (n % 140) (Nat.mod_lt n (by omega))

private lemma G0C_small_bound_bool :
    allBin (fun r => decide (-100 ≤ G0C r ∧ G0C r ≤ 100)) 8 0 140 = true := by
  decide

private lemma G0C_small_bound (r : ℕ) (hr : r < 140) : -100 ≤ G0C r ∧ G0C r ≤ 100 := by
  have h := allBin_eq_true (fun r => decide (-100 ≤ G0C r ∧ G0C r ≤ 100)) 8 0 140 (by omega)
    G0C_small_bound_bool r hr
  simpa using h

private lemma F0_ge_neg_bound (r : ℕ) (hr : r < 1260) : -(10000 : ℤ) ≤ F0 r := by
  unfold F0
  have hterm : ∀ j ∈ Finset.range (r / 90 + 1), -(120 : ℤ) ≤ (-1 : ℤ) ^ j * G0 (r - 90 * j) := by
    intro j _
    rw [G0_mod, ← G0C_eq _ (by omega)]
    have hb := G0C_small_bound ((r - 90 * j) % 140) (Nat.mod_lt _ (by omega))
    have hq : (r - 90 * j) / 140 ≤ 8 := by omega
    have hq' : (0 : ℤ) ≤ (((r - 90 * j) / 140 : ℕ) : ℤ) ∧
        (((r - 90 * j) / 140 : ℕ) : ℤ) ≤ 8 := by omega
    rcases neg_one_pow_eq_or ℤ j with h1 | h1 <;> rw [h1] <;> omega
  have hsum : (∑ _j ∈ Finset.range (r / 90 + 1), (-(120 : ℤ))) ≤
      ∑ j ∈ Finset.range (r / 90 + 1), (-1 : ℤ) ^ j * G0 (r - 90 * j) :=
    Finset.sum_le_sum hterm
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hc : (r / 90 + 1 : ℕ) ≤ 14 := by omega
  have hc' : ((r / 90 + 1 : ℕ) : ℤ) ≤ 14 := by exact_mod_cast hc
  linarith

private lemma F0_eventually_nonneg : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ F0 n := by
  refine ⟨1260 * 5000, fun n hn => ?_⟩
  have hstep : ∀ q r : ℕ, F0 r + 2 * (q : ℤ) ≤ F0 (r + 1260 * q) := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : r + 1260 * (q + 1) = (r + 1260 * q) + 1260 := by omega
      rw [heq]
      have hs := F0_step_ge_two (r + 1260 * q)
      push_cast
      linarith
  have hdiv : n = n % 1260 + 1260 * (n / 1260) := by omega
  have hq : 5000 ≤ n / 1260 := by omega
  have hq' : (5000 : ℤ) ≤ ((n / 1260 : ℕ) : ℤ) := by exact_mod_cast hq
  have hb := F0_ge_neg_bound (n % 1260) (Nat.mod_lt n (by omega))
  have hs := hstep (n / 1260) (n % 1260)
  rw [← hdiv] at hs
  linarith

private lemma F1_add_1260 (n : ℕ) :
    F1 (n + 1260) - F1 n = 14 * F0 n +
      ∑ j ∈ Finset.range 14,
        (-1 : ℤ) ^ j * ((j : ℤ) * G0 (n + 1260 - 90 * j) + G1 (n + 1260 - 90 * j)) := by
  unfold F1 F0
  have hdiv : (n + 1260) / 90 + 1 = 14 + (n / 90 + 1) := by omega
  rw [hdiv, sum_range_split]
  have htail :
      (∑ i ∈ Finset.range (n / 90 + 1),
        (-1 : ℤ) ^ (14 + i) *
          (((14 + i : ℕ) : ℤ) * G0 (n + 1260 - 90 * (14 + i)) +
            G1 (n + 1260 - 90 * (14 + i)))) =
      14 * (∑ j ∈ Finset.range (n / 90 + 1), (-1 : ℤ) ^ j * G0 (n - 90 * j)) +
      (∑ j ∈ Finset.range (n / 90 + 1),
        (-1 : ℤ) ^ j * ((j : ℤ) * G0 (n - 90 * j) + G1 (n - 90 * j))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : n + 1260 - 90 * (14 + i) = n - 90 * i := by omega
    have hpow : (-1 : ℤ) ^ (14 + i) = (-1 : ℤ) ^ i := by
      rw [pow_add]
      norm_num
    rw [heq, hpow]
    push_cast
    ring
  rw [htail]
  ring

private lemma G1_add_1260_diff_step (m : ℕ) :
    (G1 (m + 2520) - G1 (m + 1260)) - (G1 (m + 1260) - G1 m) = 7776 := by
  have h1 := G1_mod (m + 2520)
  have h2 := G1_mod (m + 1260)
  have h3 := G1_mod m
  have hm1 : (m + 2520) % 140 = m % 140 := by omega
  have hm2 : (m + 1260) % 140 = m % 140 := by omega
  have hd1 : (m + 2520) / 140 = m / 140 + 18 := by omega
  have hd2 : (m + 1260) / 140 = m / 140 + 9 := by omega
  rw [hm1, hd1] at h1
  rw [hm2, hd2] at h2
  rw [h1, h2, h3]
  push_cast
  ring

private lemma F1_second_diff_1260_const (n : ℕ) :
    (F1 (n + 3780) - 2 * F1 (n + 2520) + F1 (n + 1260)) =
    (F1 (n + 2520) - 2 * F1 (n + 1260) + F1 n) := by
  have ha := F1_add_1260 (n + 2520)
  have hb := F1_add_1260 (n + 1260)
  have hc := F1_add_1260 n
  have ea : n + 2520 + 1260 = n + 3780 := by omega
  have eb : n + 1260 + 1260 = n + 2520 := by omega
  rw [ea] at ha
  rw [eb] at hb
  have hF0 : (F0 (n + 2520) - F0 (n + 1260)) = (F0 (n + 1260) - F0 n) := by
    have p : ∀ k : ℕ, F0 (n + 140 * k + 1260) - F0 (n + 140 * k) = F0 (n + 1260) - F0 n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have heq : n + 140 * (k + 1) = (n + 140 * k) + 140 := by omega
        rw [heq, F0_diff_140, ih]
    have h9 := p 9
    have e9a : n + 140 * 9 + 1260 = n + 2520 := by omega
    have e9b : n + 140 * 9 = n + 1260 := by omega
    rw [e9a, e9b] at h9
    exact h9
  have hG0 : ∀ j < 14,
      (G0 (n + 3780 - 90 * j) - G0 (n + 2520 - 90 * j)) -
      (G0 (n + 2520 - 90 * j) - G0 (n + 1260 - 90 * j)) = 0 := by
    intro j hj
    rw [G0_mod (n + 3780 - 90 * j), G0_mod (n + 2520 - 90 * j), G0_mod (n + 1260 - 90 * j)]
    have m1 : (n + 3780 - 90 * j) % 140 = (n + 1260 - 90 * j) % 140 := by omega
    have m2 : (n + 2520 - 90 * j) % 140 = (n + 1260 - 90 * j) % 140 := by omega
    have d1 : (n + 3780 - 90 * j) / 140 = (n + 1260 - 90 * j) / 140 + 18 := by omega
    have d2 : (n + 2520 - 90 * j) / 140 = (n + 1260 - 90 * j) / 140 + 9 := by omega
    rw [m1, m2, d1, d2]
    push_cast
    ring
  have hG1 : ∀ j < 14,
      (G1 (n + 3780 - 90 * j) - G1 (n + 2520 - 90 * j)) -
      (G1 (n + 2520 - 90 * j) - G1 (n + 1260 - 90 * j)) = 7776 := by
    intro j hj
    have s := G1_add_1260_diff_step (n + 1260 - 90 * j)
    have e1 : n + 1260 - 90 * j + 2520 = n + 3780 - 90 * j := by omega
    have e2 : n + 1260 - 90 * j + 1260 = n + 2520 - 90 * j := by omega
    rw [e1, e2] at s
    exact s
  have hsum :
      ((∑ j ∈ Finset.range 14, (-1 : ℤ) ^ j * ((j : ℤ) * G0 (n + 3780 - 90 * j) + G1 (n + 3780 - 90 * j))) -
       (∑ j ∈ Finset.range 14, (-1 : ℤ) ^ j * ((j : ℤ) * G0 (n + 2520 - 90 * j) + G1 (n + 2520 - 90 * j)))) -
      ((∑ j ∈ Finset.range 14, (-1 : ℤ) ^ j * ((j : ℤ) * G0 (n + 2520 - 90 * j) + G1 (n + 2520 - 90 * j))) -
       (∑ j ∈ Finset.range 14, (-1 : ℤ) ^ j * ((j : ℤ) * G0 (n + 1260 - 90 * j) + G1 (n + 1260 - 90 * j)))) = 0 := by
    simp only [← Finset.sum_sub_distrib]
    have hcongr :
        (∑ j ∈ Finset.range 14,
          (((-1 : ℤ) ^ j * ((j : ℤ) * G0 (n + 3780 - 90 * j) + G1 (n + 3780 - 90 * j)) -
            (-1 : ℤ) ^ j * ((j : ℤ) * G0 (n + 2520 - 90 * j) + G1 (n + 2520 - 90 * j))) -
           ((-1 : ℤ) ^ j * ((j : ℤ) * G0 (n + 2520 - 90 * j) + G1 (n + 2520 - 90 * j)) -
            (-1 : ℤ) ^ j * ((j : ℤ) * G0 (n + 1260 - 90 * j) + G1 (n + 1260 - 90 * j))))) =
        ∑ j ∈ Finset.range 14, (-1 : ℤ) ^ j * 7776 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < 14 := Finset.mem_range.mp hj
      have hg0 := hG0 j hj'
      have hg1 := hG1 j hj'
      have hlin :
          (((j : ℤ) * G0 (n + 3780 - 90 * j) + G1 (n + 3780 - 90 * j)) -
           ((j : ℤ) * G0 (n + 2520 - 90 * j) + G1 (n + 2520 - 90 * j))) -
          (((j : ℤ) * G0 (n + 2520 - 90 * j) + G1 (n + 2520 - 90 * j)) -
           ((j : ℤ) * G0 (n + 1260 - 90 * j) + G1 (n + 1260 - 90 * j))) = 7776 := by
        have t0 : (j : ℤ) * ((G0 (n + 3780 - 90 * j) - G0 (n + 2520 - 90 * j)) -
            (G0 (n + 2520 - 90 * j) - G0 (n + 1260 - 90 * j))) = 0 := by rw [hg0]; ring
        linarith
      calc
        ((-1 : ℤ) ^ j * ((j : ℤ) * G0 (n + 3780 - 90 * j) + G1 (n + 3780 - 90 * j)) -
          (-1 : ℤ) ^ j * ((j : ℤ) * G0 (n + 2520 - 90 * j) + G1 (n + 2520 - 90 * j))) -
        ((-1 : ℤ) ^ j * ((j : ℤ) * G0 (n + 2520 - 90 * j) + G1 (n + 2520 - 90 * j)) -
          (-1 : ℤ) ^ j * ((j : ℤ) * G0 (n + 1260 - 90 * j) + G1 (n + 1260 - 90 * j)))
            = (-1 : ℤ) ^ j * ((((j : ℤ) * G0 (n + 3780 - 90 * j) + G1 (n + 3780 - 90 * j)) -
                ((j : ℤ) * G0 (n + 2520 - 90 * j) + G1 (n + 2520 - 90 * j))) -
              (((j : ℤ) * G0 (n + 2520 - 90 * j) + G1 (n + 2520 - 90 * j)) -
                ((j : ℤ) * G0 (n + 1260 - 90 * j) + G1 (n + 1260 - 90 * j)))) := by ring
        _ = (-1 : ℤ) ^ j * 7776 := by rw [hlin]
    rw [hcongr]
    decide
  linarith

private def F1Fast (n : ℕ) : ℤ :=
  sumBin (fun j =>
    (if j % 2 = 0 then (1 : ℤ) else -1) *
      ((j : ℤ) * G0Fast (n - 90 * j) + G1Fast (n - 90 * j))) 6 0 (n / 90 + 1)

private lemma F1Fast_eq (n : ℕ) (hn : n < 5000) : F1Fast n = F1 n := by
  unfold F1Fast F1
  rw [sumBin_eq_finset_sum _ 6 0 (n / 90 + 1) (by omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [zero_add]
  rw [neg_one_pow_eq_mod2, G0Fast_eq, G1Fast_eq]

private lemma F1_base_2 : F1 2 = -1 := by
  rw [← F1Fast_eq 2 (by omega)]
  decide

private lemma F1_base_1262 : F1 1262 = -428 := by
  rw [← F1Fast_eq 1262 (by omega)]
  decide

private def F0Fast (n : ℕ) : ℤ :=
  sumBin (fun j => (if j % 2 = 0 then (1 : ℤ) else -1) * G0Fast (n - 90 * j)) 5 0 (n / 90 + 1)

private lemma F0Fast_eq (n : ℕ) (hn : n < 2500) : F0Fast n = F0 n := by
  unfold F0Fast F0
  rw [sumBin_eq_finset_sum _ 5 0 (n / 90 + 1) (by omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [zero_add]
  rw [neg_one_pow_eq_mod2, G0Fast_eq]

private lemma F0_base_1262 : F0 1262 = 1 := by
  rw [← F0Fast_eq 1262 (by omega)]
  decide

private def stepF1_2522 (lo len : ℕ) : ℤ :=
  sumBin (fun j =>
    (if j % 2 = 0 then (1 : ℤ) else -1) *
      ((j : ℤ) * G0Fast (2522 - 90 * j) + G1Fast (2522 - 90 * j))) 4 lo len

private lemma stepF1_2522_lo : stepF1_2522 0 7 = 8518 := by decide
private lemma stepF1_2522_hi : stepF1_2522 7 7 = -9579 := by decide

private lemma F1_base_2522 : F1 2522 = -1475 := by
  have h := F1_add_1260 1262
  have heq : 1262 + 1260 = 2522 := by omega
  rw [heq, F1_base_1262, F0_base_1262] at h
  have hsum :
      (∑ j ∈ Finset.range 14,
        (-1 : ℤ) ^ j * ((j : ℤ) * G0 (2522 - 90 * j) + G1 (2522 - 90 * j))) =
      stepF1_2522 0 7 + stepF1_2522 7 7 := by
    have h14 : (14 : ℕ) = 7 + 7 := by omega
    rw [h14, sum_range_split]
    have hlo : (∑ j ∈ Finset.range 7,
        (-1 : ℤ) ^ j * ((j : ℤ) * G0 (2522 - 90 * j) + G1 (2522 - 90 * j))) =
        stepF1_2522 0 7 := by
      unfold stepF1_2522
      rw [sumBin_eq_finset_sum _ 4 0 7 (by omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [zero_add]
      rw [neg_one_pow_eq_mod2, G0Fast_eq, G1Fast_eq]
    have hhi : (∑ j ∈ Finset.range 7,
        (-1 : ℤ) ^ (7 + j) * (((7 + j : ℕ) : ℤ) * G0 (2522 - 90 * (7 + j)) + G1 (2522 - 90 * (7 + j)))) =
        stepF1_2522 7 7 := by
      unfold stepF1_2522
      rw [sumBin_eq_finset_sum _ 4 7 7 (by omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_one_pow_eq_mod2, G0Fast_eq, G1Fast_eq]
    rw [hlo, hhi]
  rw [hsum, stepF1_2522_lo, stepF1_2522_hi] at h
  omega

private lemma F1_ap_neg (q : ℕ) : F1 (2 + 1260 * q) < 0 := by
  have hform : ∀ k : ℕ, F1 (2 + 1260 * k) = -310 * (k : ℤ) ^ 2 - 117 * (k : ℤ) - 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => simpa using F1_base_2
      | 1 => simpa using F1_base_1262
      | 2 => simpa using F1_base_2522
      | k + 3 =>
        have h0 := ih k (by omega)
        have h1 := ih (k + 1) (by omega)
        have h2 := ih (k + 2) (by omega)
        have hs := F1_second_diff_1260_const (2 + 1260 * k)
        have e1 : 2 + 1260 * k + 3780 = 2 + 1260 * (k + 3) := by omega
        have e2 : 2 + 1260 * k + 2520 = 2 + 1260 * (k + 2) := by omega
        have e3 : 2 + 1260 * k + 1260 = 2 + 1260 * (k + 1) := by omega
        rw [e1, e2, e3] at hs
        rw [h0, h1, h2] at hs
        push_cast at hs ⊢
        linarith
  rw [hform q]
  nlinarith

private def tuples4 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.range (n / 5 + 1)) ×ˢ
    ((Finset.range (n / 7 + 1)) ×ˢ
      ((Finset.range (n / 2 + 1)) ×ˢ (Finset.range (n / 90 + 1))))).filter
    fun t => 5 * t.1 + 7 * t.2.1 + 2 * t.2.2.1 + 90 * t.2.2.2 = n

private lemma mem_tuples4 (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) :
    t ∈ tuples4 n ↔ 5 * t.1 + 7 * t.2.1 + 2 * t.2.2.1 + 90 * t.2.2.2 = n := by
  simp only [tuples4, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, h⟩

private def partToTuple {n : ℕ} (p : Nat.Partition n) : ℕ × ℕ × ℕ × ℕ :=
  (p.parts.count 5, p.parts.count 7, p.parts.count 2, p.parts.count 90)

private def tupleToMultiset (t : ℕ × ℕ × ℕ × ℕ) : Multiset ℕ :=
  Multiset.replicate t.1 5 + Multiset.replicate t.2.1 7 +
    Multiset.replicate t.2.2.1 2 + Multiset.replicate t.2.2.2 90

private lemma multiset_eq_tupleToMultiset (s : Multiset ℕ) (hs : ∀ a ∈ s, a ∈ A9939) :
    s = tupleToMultiset (s.count 5, s.count 7, s.count 2, s.count 90) := by
  ext a
  simp only [tupleToMultiset, Multiset.count_add, Multiset.count_replicate]
  by_cases ha : a ∈ A9939
  · simp only [A9939, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp
  · have hnot : a ∉ s := fun h => ha (hs a h)
    have hc : s.count a = 0 := Multiset.count_eq_zero.mpr hnot
    have hne : a ≠ 5 ∧ a ≠ 7 ∧ a ≠ 2 ∧ a ≠ 90 := by
      simp only [A9939, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
      exact ha
    simp [hc, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.symm]

private lemma card_partitions_eq_card_tuples4 (j n : ℕ) :
    Nat.card {p : Nat.Partition n // (∀ a ∈ p.parts, a ∈ A9939) ∧ p.parts.card = j} =
      ((tuples4 n).filter (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = j)).card := by
  let e : {p : Nat.Partition n // (∀ a ∈ p.parts, a ∈ A9939) ∧ p.parts.card = j} ≃
      {t : ℕ × ℕ × ℕ × ℕ // t ∈ (tuples4 n).filter (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = j)} :=
    { toFun := fun ⟨p, hp⟩ =>
        ⟨partToTuple p, by
          simp only [Finset.mem_filter, mem_tuples4]
          have hm := multiset_eq_tupleToMultiset p.parts hp.1
          have hsum := p.parts_sum
          have hcard := hp.2
          rw [hm] at hsum hcard
          simp only [tupleToMultiset, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
            Multiset.card_add, Multiset.card_replicate] at hsum hcard
          exact ⟨by dsimp [partToTuple]; omega, by dsimp [partToTuple]; omega⟩⟩
      invFun := fun ⟨t, ht⟩ =>
        ⟨⟨tupleToMultiset t,
          by
            intro a ha
            simp only [tupleToMultiset, Multiset.mem_add, Multiset.mem_replicate] at ha
            rcases ha with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> omega,
          by
            simp only [Finset.mem_filter, mem_tuples4] at ht
            simp only [tupleToMultiset, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
            omega⟩,
          by
            simp only [Finset.mem_filter, mem_tuples4] at ht
            refine ⟨?_, ?_⟩
            · intro a ha
              simp only [tupleToMultiset, Multiset.mem_add, Multiset.mem_replicate] at ha
              simp only [A9939, Set.mem_insert_iff, Set.mem_singleton_iff]
              rcases ha with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> simp
            · simp only [tupleToMultiset, Multiset.card_add, Multiset.card_replicate]
              omega⟩
      left_inv := fun ⟨p, hp⟩ => by
        ext1
        ext1
        exact (multiset_eq_tupleToMultiset p.parts hp.1).symm
      right_inv := fun ⟨t, _⟩ => by
        ext1
        simp only [partToTuple, tupleToMultiset, Multiset.count_add, Multiset.count_replicate]
        ext <;> simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma signed_S_eq_sum_tuples4 (k n : ℕ) :
    (-1 : ℤ) ^ n *
      (∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ j * (j : ℤ) ^ k *
          (Nat.card {p : Nat.Partition n // (∀ a ∈ p.parts, a ∈ A9939) ∧ p.parts.card = j} : ℤ)) =
    ∑ t ∈ tuples4 n,
      (-1 : ℤ) ^ (t.2.2.1 + t.2.2.2) *
        ((t.1 + t.2.1 + t.2.2.1 + t.2.2.2 : ℕ) : ℤ) ^ k := by
  rw [Finset.mul_sum]
  have hstep1 :
      (∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ n * ((-1 : ℤ) ^ j * (j : ℤ) ^ k *
          (Nat.card {p : Nat.Partition n // (∀ a ∈ p.parts, a ∈ A9939) ∧ p.parts.card = j} : ℤ))) =
      ∑ j ∈ Finset.range (n + 1),
        ∑ t ∈ (tuples4 n).filter (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = j),
          (-1 : ℤ) ^ (t.2.2.1 + t.2.2.2) *
            ((t.1 + t.2.1 + t.2.2.1 + t.2.2.2 : ℕ) : ℤ) ^ k := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [card_partitions_eq_card_tuples4 j n]
    have hconst :
        (∑ t ∈ (tuples4 n).filter (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = j),
          (-1 : ℤ) ^ (t.2.2.1 + t.2.2.2) *
            ((t.1 + t.2.1 + t.2.2.1 + t.2.2.2 : ℕ) : ℤ) ^ k) =
        ∑ _t ∈ (tuples4 n).filter (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = j),
          (-1 : ℤ) ^ n * ((-1 : ℤ) ^ j * (j : ℤ) ^ k) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Finset.mem_filter, mem_tuples4] at ht
      rcases ht with ⟨htsum, htcard⟩
      rw [htcard]
      have heven : n + j = 2 * (3 * t.1 + 4 * t.2.1 + t.2.2.1 + 45 * t.2.2.2) +
          (t.2.2.1 + t.2.2.2) := by omega
      have hpow : (-1 : ℤ) ^ n * (-1 : ℤ) ^ j = (-1 : ℤ) ^ (t.2.2.1 + t.2.2.2) := by
        rw [← pow_add, heven, pow_add, pow_mul]
        norm_num
      rw [← mul_assoc, hpow]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hstep1]
  exact Finset.sum_fiberwise_of_maps_to
    (s := tuples4 n)
    (t := Finset.range (n + 1))
    (g := fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2)
    (f := fun t => (-1 : ℤ) ^ (t.2.2.1 + t.2.2.2) *
      ((t.1 + t.2.1 + t.2.2.1 + t.2.2.2 : ℕ) : ℤ) ^ k)
    (fun t ht => by
      rw [mem_tuples4] at ht
      rw [Finset.mem_range]
      omega)

private lemma tuples4_sum_eq_F0 (n : ℕ) :
    (∑ t ∈ tuples4 n, (-1 : ℤ) ^ (t.2.2.1 + t.2.2.2) *
      ((t.1 + t.2.1 + t.2.2.1 + t.2.2.2 : ℕ) : ℤ) ^ 0) = F0 n := by
  simp only [pow_zero, mul_one]
  unfold F0 G0 g0
  simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_sigma', Finset.sum_sigma', ← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun t _ => ⟨⟨t.2.2.2, t.2.2.1⟩, t.1⟩)
    (fun s _ => (s.2, (n - 90 * s.1.1 - 2 * s.1.2 - 5 * s.2) / 7, s.1.2, s.1.1))
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_tuples4] at ht
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hs
    rw [mem_tuples4]
    dsimp
    omega
  · intro t ht
    rw [mem_tuples4] at ht
    exact Prod.ext rfl (Prod.ext (by dsimp; omega) (Prod.ext rfl rfl))
  · intro s _
    rfl
  · intro t _
    dsimp
    rw [add_comm t.2.2.1 t.2.2.2, pow_add]

private lemma tuples4_sum_eq_F1 (n : ℕ) :
    (∑ t ∈ tuples4 n, (-1 : ℤ) ^ (t.2.2.1 + t.2.2.2) *
      ((t.1 + t.2.1 + t.2.2.1 + t.2.2.2 : ℕ) : ℤ) ^ 1) = F1 n := by
  simp only [pow_one]
  have hF1 : F1 n =
      ∑ j ∈ Finset.range (n / 90 + 1),
        ∑ v1 ∈ Finset.range ((n - 90 * j) / 2 + 1),
          ∑ u1 ∈ Finset.range ((n - 90 * j - 2 * v1) / 5 + 1),
            if (n - 90 * j - 2 * v1 - 5 * u1) % 7 = 0 then
              (-1 : ℤ) ^ (v1 + j) *
                ((u1 + (n - 90 * j - 2 * v1 - 5 * u1) / 7 + v1 + j : ℕ) : ℤ)
            else 0 := by
    unfold F1 G0 G1 g0 g1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v1 _ => ?_
    have hinner :
        (-1 : ℤ) ^ j * ((j : ℤ) * ((-1 : ℤ) ^ v1 *
          ∑ u1 ∈ Finset.range ((n - 90 * j - 2 * v1) / 5 + 1),
            if (n - 90 * j - 2 * v1 - 5 * u1) % 7 = 0 then (1 : ℤ) else 0)) +
        (-1 : ℤ) ^ j * ((-1 : ℤ) ^ v1 *
          ((v1 : ℤ) * (∑ u1 ∈ Finset.range ((n - 90 * j - 2 * v1) / 5 + 1),
              if (n - 90 * j - 2 * v1 - 5 * u1) % 7 = 0 then (1 : ℤ) else 0) +
            ∑ u1 ∈ Finset.range ((n - 90 * j - 2 * v1) / 5 + 1),
              if (n - 90 * j - 2 * v1 - 5 * u1) % 7 = 0
              then ((u1 + (n - 90 * j - 2 * v1 - 5 * u1) / 7 : ℕ) : ℤ) else 0)) =
        ∑ u1 ∈ Finset.range ((n - 90 * j - 2 * v1) / 5 + 1),
          if (n - 90 * j - 2 * v1 - 5 * u1) % 7 = 0 then
            (-1 : ℤ) ^ (v1 + j) *
              ((u1 + (n - 90 * j - 2 * v1 - 5 * u1) / 7 + v1 + j : ℕ) : ℤ)
          else 0 := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u1 _ => ?_
      split_ifs
      · rw [add_comm v1 j, pow_add]
        push_cast
        ring
      · ring
    exact hinner
  rw [hF1, Finset.sum_sigma', Finset.sum_sigma', ← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun t _ => ⟨⟨t.2.2.2, t.2.2.1⟩, t.1⟩)
    (fun s _ => (s.2, (n - 90 * s.1.1 - 2 * s.1.2 - 5 * s.2) / 7, s.1.2, s.1.1))
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_tuples4] at ht
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hs
    rw [mem_tuples4]
    dsimp
    omega
  · intro t ht
    rw [mem_tuples4] at ht
    exact Prod.ext rfl (Prod.ext (by dsimp; omega) (Prod.ext rfl rfl))
  · intro s _
    rfl
  · intro t ht
    rw [mem_tuples4] at ht
    dsimp
    congr 1
    exact_mod_cast (show t.1 + t.2.1 + t.2.2.1 + t.2.2.2 =
      t.1 + (n - 90 * t.2.2.2 - 2 * t.2.2.1 - 5 * t.1) / 7 + t.2.2.1 + t.2.2.2 by omega)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h0 : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 ≤ (-1 : ℤ) ^ n *
        (∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ j * (j : ℤ) ^ 0 *
            (Nat.card {p : Nat.Partition n //
              (∀ a ∈ p.parts, a ∈ A9939) ∧ p.parts.card = j} : ℤ)) := by
    rcases F0_eventually_nonneg with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have heq := (signed_S_eq_sum_tuples4 0 n).trans (tuples4_sum_eq_F0 n)
    rw [heq]
    exact hN n hn
  have h1 := h A9939 A9939_pos 0 h0 1
  rcases h1 with ⟨N, hN⟩
  have hneg := F1_ap_neg N
  have hge : N ≤ 2 + 1260 * N := by omega
  have hpos := hN (2 + 1260 * N) hge
  have heq :
      (-1 : ℤ) ^ (2 + 1260 * N) *
        (∑ j ∈ Finset.range (2 + 1260 * N + 1),
          (-1 : ℤ) ^ j * (j : ℤ) ^ (0 + 1) *
            (Nat.card {p : Nat.Partition (2 + 1260 * N) //
              (∀ a ∈ p.parts, a ∈ A9939) ∧ p.parts.card = j} : ℤ)) =
      F1 (2 + 1260 * N) := by
    simpa only [zero_add] using
      (signed_S_eq_sum_tuples4 1 (2 + 1260 * N)).trans (tuples4_sum_eq_F1 (2 + 1260 * N))
  linarith
