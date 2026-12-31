import InfiniteContinuation

namespace DecimalStream

open DecimalStreamTerminalContinuation

/-- A decimal rotation that clears the remainder threshold can be followed
by a term above any prescribed cutoff. The successor satisfies the original,
unrotated criterion. The word identity uses the frozen decimal representation. -/
theorem largeContinuation_of_rotation (k rotation d x cutoff : ℕ)
    (rotationBound : rotation ≤ k)
    (lower : 10 ^ k ≤ d) (upper : d < 10 ^ (k + 1) - 1)
    (admissible : 10 ^ k ≤ (d * 10 ^ rotation + x) % (10 ^ (k + 1) - 1)) :
    ∃ y r : ℕ, cutoff < y ∧ x < y ∧
      10 ^ k ≤ r ∧ r < 10 ^ (k + 1) - 1 ∧
      10 ^ k ≤ (r + y) % (10 ^ (k + 1) - 1) ∧
      writtenDecimal d ++ writtenDecimal y =
        writtenDecimal (y - x) ++ writtenDecimal r := by
  let M := (10 : ℕ) ^ (k + 1) - 1
  let e := d * 10 ^ rotation
  let slope := e % M
  let r := (e + x) % M
  have placePositive : 0 < (10 : ℕ) ^ k := Nat.pow_pos (by decide)
  have hdPositive : 0 < d := placePositive.trans_le lower
  have hM : 0 < M := hdPositive.trans upper
  have hBase : M + 1 = (10 : ℕ) ^ (k + 1) := by
    have basePositive : 0 < (10 : ℕ) ^ (k + 1) := Nat.pow_pos (by decide)
    dsimp [M]
    omega
  have hSlope : 0 < slope := by
    by_contra! zeroSlope
    have heMod : e % M = 0 := Nat.eq_zero_of_le_zero zeroSlope
    have hMultiple : e = M * (e / M) := by
      simpa only [heMod, Nat.zero_add] using (Nat.mod_add_div e M).symm
    have hUnrotate : e * 10 ^ (k + 1 - rotation) = d * (M + 1) := by
      dsimp [e]
      rw [Nat.mul_assoc, ← Nat.pow_add, show rotation + (k + 1 - rotation) = k + 1 by omega,
        hBase]
    have hImpossible : d * (M + 1) = M * (e / M * 10 ^ (k + 1 - rotation)) := by
      calc
        d * (M + 1) = e * 10 ^ (k + 1 - rotation) := hUnrotate.symm
        _ = M * (e / M * 10 ^ (k + 1 - rotation)) := by
          conv_lhs => rw [hMultiple]
          exact Nat.mul_assoc _ _ _
    have hMod := congrArg (fun n : ℕ => n % M) hImpossible
    change (d * (M + 1)) % M = (M * (e / M * 10 ^ (k + 1 - rotation))) % M at hMod
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d M, Nat.add_comm (M * d),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show d < M from upper)] at hMod
    have hdZero : d = 0 := by simpa using hMod
    omega
  let a := (e + x) / M + 2 * r
  obtain ⟨j, hj, hUpper⟩ :=
    affineOrbitLarge hSlope (Nat.mod_lt e hM) a (max x cutoff)
  let B := 10 ^ rotation * (M + 1) ^ j
  let Q := (d * B + x) / M
  let y := (M + 1) * Q + r
  have hExponent : B = (10 : ℕ) ^ (rotation + (k + 1) * j) := by
    dsimp [B]
    rw [hBase, Nat.pow_add 10 rotation ((k + 1) * j), Nat.pow_mul]
  have hScaled : d * B + x = e * (M + 1) ^ j + x := by
    simp only [B, e, Nat.mul_assoc]
  have rSmall : r < M := Nat.mod_lt _ hM
  have split : d * B + x = M * Q + r := by
    have h := (Nat.mod_add_div (d * B + x) M).symm
    calc
      d * B + x = (d * B + x) % M + M * Q := h
      _ = M * Q + r := by
        rw [hScaled, continuationRemainderOrbit, Nat.add_comm]
  have big : j < B :=
    (Nat.lt_pow_self (n := j) (a := M + 1) (by omega)).trans_le
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have xSmall : x < B := ((Nat.le_max_left _ _).trans hj).trans_lt big
  have cutoffSmall : cutoff < B := ((Nat.le_max_right _ _).trans hj).trans_lt big
  have capacity : d * B + x < M * B := by
    have mulBound := Nat.mul_le_mul_right B (Nat.succ_le_of_lt (show d < M from upper))
    rw [Nat.succ_mul] at mulBound
    omega
  have growth : cutoff < y := by
    obtain ⟨_, hLower, _, _, _⟩ :=
      continuationStep split capacity rSmall (show 1 ≤ d by omega)
    change 1 * B ≤ y - x at hLower
    simp only [Nat.one_mul] at hLower
    omega
  have quotientOrbit : Q % M = ((e + x) / M + e * j) % M := by
    dsimp [Q]
    rw [hScaled, continuationQuotientOrbit _ _ _ _ hM]
  have slopeOrbit : (a + e * j) % M = (a + slope * j) % M := by
    have he : e = slope + M * (e / M) := (Nat.mod_add_div e M).symm
    have hShift : a + e * j = a + slope * j + M * (e / M * j) := by
      conv_lhs => rw [he]
      ring
    rw [hShift, Nat.add_mul_mod_self_left]
  have yMod : (r + y) % M = (a + slope * j) % M := by
    have sumEq : r + y = Q + 2 * r + M * Q := by dsimp [y]; ring
    rw [sumEq, Nat.add_mul_mod_self_left, ← Nat.mod_add_mod Q M (2 * r),
      quotientOrbit, Nat.mod_add_mod, ← slopeOrbit]
    congr 1
    dsimp [a]
    omega
  have good : 10 ^ k ≤ (r + y) % M := by
    rw [yMod]
    have hPlace : M = 10 ^ k * 10 - 1 := by simp only [M, Nat.pow_succ]
    have hBound := hPlace.symm.trans_le hUpper
    omega
  have split' := split
  have capacity' := capacity
  rw [hExponent] at split' capacity'
  obtain ⟨growing, word⟩ := continuationWord split' capacity' rSmall lower admissible
  rw [← hBase] at growing word
  exact ⟨y, r, growth, growing, admissible, rSmall, good, word⟩

/-- The rotation criterion gives an infinite extension of any positive,
distinct term prefix balanced except for its stated terminal residual. -/
theorem exists_compatible_extension_of_rotated_residual
    (seed : ℕ → ℕ) (s k rotation d cutoff : ℕ)
    (positive : ∀ i ≤ s, 0 < seed i)
    (distinct : ∀ i ≤ s, ∀ j ≤ s, seed i = seed j → i = j)
    (bounded : ∀ i ≤ s, seed i ≤ cutoff)
    (balance : writtenTerms seed (s + 1) = writtenDifferences seed s ++ writtenDecimal d)
    (rotationBound : rotation ≤ k)
    (lower : 10 ^ k ≤ d) (upper : d < 10 ^ (k + 1) - 1)
    (admissible : 10 ^ k ≤ (d * 10 ^ rotation + seed s) % (10 ^ (k + 1) - 1)) :
    ∃ a, compatible a ∧ ∀ i ≤ s, a i = seed i := by
  obtain ⟨y, r, above, grow, rLower, rUpper, rGood, word⟩ :=
    largeContinuation_of_rotation k rotation d (seed s) cutoff rotationBound lower upper admissible
  let nextSeed (i : ℕ) := if i = s + 1 then y else seed i
  have agrees (i : ℕ) (hi : i ≤ s) : nextSeed i = seed i := by
    simp only [nextSeed, ite_eq_right (show i ≠ s + 1 by omega)]
  have nextValue : nextSeed (s + 1) = y := by simp only [nextSeed, ite_eq_left rfl]
  have nextPositive : ∀ i ≤ s + 1, 0 < nextSeed i := by
    intro i hi
    by_cases equal : i = s + 1
    · simpa only [equal, nextValue] using (Nat.zero_le cutoff).trans_lt above
    · rw [agrees _ (by omega)]
      exact positive _ (by omega)
  have nextDistinct : ∀ i ≤ s + 1, ∀ j ≤ s + 1, nextSeed i = nextSeed j → i = j := by
    intro i hi j hj eq
    by_cases iNew : i = s + 1
    · by_cases jNew : j = s + 1
      · exact iNew.trans jNew.symm
      · rw [iNew, nextValue, agrees _ (by omega)] at eq
        exact False.elim (((bounded j (by omega)).trans_lt above).ne eq.symm)
    · by_cases jNew : j = s + 1
      · rw [jNew, nextValue, agrees _ (by omega)] at eq
        exact False.elim (((bounded i (by omega)).trans_lt above).ne eq)
      · rw [agrees i (by omega), agrees j (by omega)] at eq
        exact distinct i (by omega) j (by omega) eq
  have nextBounded : ∀ i ≤ s + 1, nextSeed i ≤ y := by
    intro i hi
    by_cases equal : i = s + 1
    · rw [equal, nextValue]
    · rw [agrees _ (by omega)]
      exact ((bounded i (by omega)).trans_lt above).le
  have terms : writtenTerms nextSeed (s + 1) = writtenTerms seed (s + 1) := by
    unfold writtenTerms
    apply List.flatMap_congr
    intro i hi
    rw [agrees i (Nat.le_of_lt_succ (List.mem_range.mp hi))]
  have differences : writtenDifferences nextSeed s = writtenDifferences seed s := by
    unfold writtenDifferences
    apply List.flatMap_congr
    intro i hi
    have lt := List.mem_range.mp hi
    rw [agrees i lt.le, agrees (i + 1) lt]
  have termStep : writtenTerms nextSeed (s + 1 + 1) =
      writtenTerms nextSeed (s + 1) ++ writtenDecimal y := by
    unfold writtenTerms
    rw [List.range_succ (n := s + 1), List.flatMap_append]
    simp [nextValue]
  have differenceStep : writtenDifferences nextSeed (s + 1) =
      writtenDifferences nextSeed s ++ writtenDecimal (y - seed s) := by
    unfold writtenDifferences
    rw [List.range_succ (n := s), List.flatMap_append]
    simp [agrees s le_rfl, nextValue, Nat.sub_eq_zero_of_le grow.le]
  have nextBalance : writtenTerms nextSeed (s + 1 + 1) =
      writtenDifferences nextSeed (s + 1) ++ writtenDecimal r := by
    rw [termStep, differenceStep, terms, differences, balance, List.append_assoc, word,
      ← List.append_assoc]
  obtain ⟨a, compatibleA, extension⟩ :=
    exists_compatible_extension_of_residual nextSeed (s + 1) k r y nextPositive nextDistinct
      nextBounded nextBalance rLower rUpper (by simpa only [nextValue] using rGood)
  exact ⟨a, compatibleA, fun i hi => (extension i (by omega)).trans (agrees i hi)⟩

/-- Two residues with this separation cannot both fall below the threshold
after adding the same amount modulo the period. -/
theorem rotation_separation {period lower u v x : ℕ}
    (ordered : u ≤ v) (small : v < period)
    (distanceLower : lower ≤ v - u) (distanceUpper : v - u ≤ period - lower) :
    lower ≤ (u + x) % period ∨ lower ≤ (v + x) % period := by
  by_contra! both
  have basePositive : 0 < period := by omega
  let t := (u + x) % period
  have decomposed : (v + x) % period = (t + (v - u)) % period := by
    rw [Nat.mod_add_mod]
    congr 1
    omega
  by_cases wrap : t + (v - u) < period
  · rw [decomposed, Nat.mod_eq_of_lt wrap] at both
    omega
  · have ht : t < lower := both.1
    omega

private def witnessSeed (i : ℕ) : ℕ :=
  ([1, 2, 24, 71, 56, 50] : List ℕ)[i]?.getD 0

/-- A genuine balanced prefix satisfying the rotated criterion at a point
where the original criterion fails. The chosen next term is also checked. -/
theorem strict_rotation_witness :
    writtenTerms witnessSeed 6 = writtenDifferences witnessSeed 5 ++ writtenDecimal 50 ∧
      (50 + witnessSeed 5) % 99 < 10 ∧
      10 ≤ (50 * 10 + witnessSeed 5) % 99 ∧
      writtenDecimal 50 ++ writtenDecimal 555 =
        writtenDecimal (555 - witnessSeed 5) ++ writtenDecimal 55 ∧
      10 ≤ (55 + 555) % 99 := by decide

/-- The strict witness has an infinite compatible extension. -/
theorem strict_rotation_witness_extendible :
    ∃ a, compatible a ∧ ∀ i < 6, a i = witnessSeed i := by
  have positive : ∀ i : Fin 6, 0 < witnessSeed i := by decide
  have distinct : ∀ i j : Fin 6, witnessSeed i = witnessSeed j → i = j := by decide
  have bounded : ∀ i : Fin 6, witnessSeed i ≤ 71 := by decide
  obtain ⟨a, ha, agreement⟩ :=
    exists_compatible_extension_of_rotated_residual witnessSeed 5 1 1 50 71
      (fun i hi => positive ⟨i, by omega⟩)
      (fun i hi j hj eq => congrArg Fin.val (distinct ⟨i, by omega⟩ ⟨j, by omega⟩ eq))
      (fun i hi => bounded ⟨i, by omega⟩)
      strict_rotation_witness.1 (by decide) (by decide) (by decide) strict_rotation_witness.2.2.1
  exact ⟨a, ha, fun i hi => agreement i (by omega)⟩

#print axioms largeContinuation_of_rotation
#print axioms exists_compatible_extension_of_rotated_residual
#print axioms rotation_separation
#print axioms strict_rotation_witness
#print axioms strict_rotation_witness_extendible

end DecimalStream
