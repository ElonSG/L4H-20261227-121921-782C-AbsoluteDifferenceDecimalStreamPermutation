/-
Source: jason-aelf, Lean4Human issue #2, comment 8211515434.
https://github.com/lean4human/L4H-20261227-121921-782C-AbsoluteDifferenceDecimalStreamPermutation/issues/2#issuecomment-8211515434
Original contributions: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
-/
import Target
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Find

namespace DecimalStreamTerminalContinuation

/-- Arithmetic for one continuation step, with (H=M+1) and
(dB+x=M Q+r). The two new numbers fit in the same block. -/
theorem continuationStep
    {M B d x Q r lower : ℕ}
    (hSplit : d * B + x = M * Q + r)
    (hCapacity : d * B + x < M * B)
    (hRemainder : r < M)
    (hLower : lower ≤ d) :
    let y := (M + 1) * Q + r
    d * B + Q = y - x ∧
    lower * B ≤ y - x ∧
    y - x < (M + 1) * B ∧
    y < (M + 1) * B ∧
    (M + 1) * (y - x) + r = d * ((M + 1) * B) + y := by
  let y := (M + 1) * Q + r
  have hQ : Q < B := by
    by_contra! h
    have hMul := Nat.mul_le_mul_left M h
    omega
  have hEq : y = d * B + Q + x := by
    dsimp [y]
    rw [Nat.add_mul]
    omega
  have hUpper : y < (M + 1) * B := by
    have hBound := Nat.mul_le_mul_left (M + 1) (Nat.succ_le_of_lt hQ)
    rw [Nat.mul_succ] at hBound
    omega
  have hDiff : y - x = d * B + Q := by omega
  refine ⟨hDiff.symm, ?_, by omega, hUpper, ?_⟩
  · have hBound := Nat.mul_le_mul_right B hLower
    omega
  · rw [hDiff, Nat.mul_add, Nat.mul_left_comm (M + 1) d]
    exact Nat.add_assoc _ _ _

private theorem decimalLength {k n : ℕ} (low : 10 ^ k ≤ n) (high : n < 10 ^ (k + 1)) :
    (writtenDecimal n).length = k + 1 := by
  have positive : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) low
  rw [writtenDecimal, ite_eq_right (Nat.ne_of_gt positive), List.length_reverse]
  have lower := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr low
  have upper := (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr high
  omega

private theorem decimalAppend {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    writtenDecimal p ++ writtenDecimal q =
      writtenDecimal (q + 10 ^ (writtenDecimal q).length * p) := by
  have hTotal : 0 < q + 10 ^ (writtenDecimal q).length * p :=
    Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)
  simp only [writtenDecimal, ite_eq_right (Nat.ne_of_gt hp), ite_eq_right (Nat.ne_of_gt hq)]
  rw [ite_eq_right]
  · rw [List.length_reverse, ← List.reverse_append, Nat.digits_append_digits (by decide : 0 < 10)]
  · exact Nat.ne_of_gt (by simpa only [writtenDecimal, ite_eq_right (Nat.ne_of_gt hq)] using hTotal)

/-- With the exact decimal-word definition from the frozen target, the selected
term balances all digits except the new residual. -/
theorem continuationWord
    {k j d x Q r : ℕ}
    (hSplit : d * 10 ^ j + x = (10 ^ (k + 1) - 1) * Q + r)
    (hCapacity : d * 10 ^ j + x < (10 ^ (k + 1) - 1) * 10 ^ j)
    (hRemainder : r < 10 ^ (k + 1) - 1)
    (hLower : 10 ^ k ≤ d) (hResidual : 10 ^ k ≤ r) :
    let y := 10 ^ (k + 1) * Q + r
    x < y ∧
    writtenDecimal d ++ writtenDecimal y =
      writtenDecimal (y - x) ++ writtenDecimal r := by
  have hPower : 0 < (10 : ℕ) ^ (k + 1) := Nat.pow_pos (by decide)
  have hSucc : (10 : ℕ) ^ (k + 1) - 1 + 1 = 10 ^ (k + 1) := by omega
  obtain ⟨difference, low, _, high, identity⟩ :=
    continuationStep hSplit hCapacity hRemainder hLower
  simp only [hSucc] at difference low high identity
  let y := 10 ^ (k + 1) * Q + r
  change 10 ^ k * 10 ^ j ≤ y - x at low
  change y < (10 ^ (k + 1) * 10 ^ j) at high
  have lowPower : 10 ^ (k + j) ≤ y - x := by simpa only [Nat.pow_add] using low
  have highPower : y < 10 ^ (k + j + 1) := by
    rw [show k + j + 1 = k + 1 + j by omega, Nat.pow_add]
    exact high
  have positiveDiff : 0 < y - x := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lowPower
  have growing : x < y := by omega
  have yLength : (writtenDecimal y).length = k + j + 1 :=
    decimalLength (Nat.le_trans lowPower (Nat.sub_le _ _)) highPower
  have rLength : (writtenDecimal r).length = k + 1 :=
    decimalLength hResidual (by omega)
  refine ⟨growing, ?_⟩
  have hd : 0 < d := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hLower
  have hr : 0 < r := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hResidual
  rw [decimalAppend hd (by omega : 0 < y), decimalAppend positiveDiff hr, yLength, rLength]
  have numberEq : y + 10 ^ (k + j + 1) * d = r + 10 ^ (k + 1) * (y - x) := by
    rw [show k + j + 1 = k + 1 + j by omega, Nat.pow_add]
    rw [Nat.add_comm y, Nat.mul_comm (10 ^ (k + 1) * 10 ^ j), Nat.add_comm r]
    exact identity.symm
  rw [numberEq]

/-- The linear term in the expansion of \((M+1)^j\), with a
natural-number witness for the multiple of \(M^2\). -/
theorem powerExpand (M j : ℕ) :
    ∃ t : ℕ, (M + 1) ^ j = 1 + M * j + M * M * t := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨j + (M + 1) * t, ?_⟩
    rw [Nat.pow_succ, ht]
    ring

theorem continuationRemainderOrbit (M d x j : ℕ) :
    (d * (M + 1) ^ j + x) % M = (d + x) % M := by
  obtain ⟨t, ht⟩ := powerExpand M j
  rw [ht]
  rw [show d * (1 + M * j + M * M * t) + x =
      (d + x) + M * (d * j + M * (d * t)) by ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem continuationQuotientOrbit (M d x j : ℕ) (hM : 0 < M) :
    ((d * (M + 1) ^ j + x) / M) % M = ((d + x) / M + d * j) % M := by
  obtain ⟨t, ht⟩ := powerExpand M j
  rw [ht]
  rw [show d * (1 + M * j + M * M * t) + x =
      (d + x) + M * (d * j + M * (d * t)) by ring]
  rw [Nat.add_mul_div_left _ _ hM, ← Nat.add_assoc]
  exact Nat.add_mul_mod_self_left _ _ _

/-- Any nonconstant affine residue orbit reaches the upper half, at
indices beyond every prescribed bound. -/
theorem affineOrbitLarge {M d : ℕ} (hd : 0 < d) (hdM : d < M) (a bound : ℕ) :
    ∃ j, bound ≤ j ∧ M ≤ 2 * ((a + d * j) % M) := by
  let P := fun s => ∃ j < M, (a + d * j) % M = s
  classical
  have hM : 0 < M := by omega
  have period (j : ℕ) : (a + d * (j % M)) % M = (a + d * j) % M := by
    have decomp := Nat.mod_add_div j M
    have rewrite : a + d * j = (a + d * (j % M)) + M * (d * (j / M)) := by
      nth_rw 1 [← decomp]
      ring
    rw [rewrite, Nat.add_mul_mod_self_left]
  let s := Nat.findGreatest P (M - 1)
  have hs : P s := Nat.findGreatest_spec (Nat.le_pred_of_lt (Nat.mod_lt a hM))
    ⟨0, hM, by simp⟩
  have maxBound (j : ℕ) : (a + d * j) % M ≤ s := by
    apply Nat.le_findGreatest (Nat.le_pred_of_lt (Nat.mod_lt _ hM))
    exact ⟨j % M, Nat.mod_lt _ hM, period j⟩
  obtain ⟨j, _, hj⟩ := hs
  have next : (s + d) % M ≤ s := by
    conv_lhs => rw [← hj, Nat.mod_add_mod, Nat.add_assoc, ← Nat.mul_succ]
    exact maxBound (j + 1)
  have previous : (s + (M - d)) % M ≤ s := by
    have product : d * (j + (M - 1)) + d = d * j + d * M := by
      rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_succ]
      congr 2
      omega
    have sumEq : a + d * (j + (M - 1)) = (a + d * j + (M - d)) + M * (d - 1) := by
      have h : M * (d - 1) = M * d - M := Nat.mul_sub_one _ _
      have hle : M ≤ M * d := Nat.le_mul_of_pos_right _ hd
      rw [h]
      rw [Nat.mul_comm d M] at product
      omega
    have maximal := maxBound (j + (M - 1))
    rw [sumEq, Nat.add_mul_mod_self_left, ← Nat.mod_add_mod (a + d * j) M (M - d), hj]
      at maximal
    exact maximal
  have lower₁ : M ≤ s + d := by
    by_contra! h
    rw [Nat.mod_eq_of_lt h] at next
    omega
  have lower₂ : d ≤ s := by
    by_contra! h
    rw [Nat.mod_eq_of_lt (show s + (M - d) < M by omega)] at previous
    omega
  refine ⟨j + M * bound, ?_, ?_⟩
  · have hMul := Nat.mul_le_mul_right bound (show 1 ≤ M by omega)
    simp only [Nat.one_mul] at hMul
    omega
  · have shift : a + d * (j + M * bound) = (a + d * j) + M * (d * bound) := by ring
    rw [shift, Nat.add_mul_mod_self_left, hj]
    omega

/-- From an admissible residual, extend by a term above any given cutoff,
leaving another admissible residual and preserving the exact decimal identity. -/
theorem largeContinuation (k d x cutoff : ℕ)
    (hd : 10 ^ k ≤ d) (hdM : d < 10 ^ (k + 1) - 1)
    (hAdmissible : 10 ^ k ≤ (d + x) % (10 ^ (k + 1) - 1)) :
    ∃ y r : ℕ, cutoff < y ∧ x < y ∧
      10 ^ k ≤ r ∧ r < 10 ^ (k + 1) - 1 ∧
      10 ^ k ≤ (r + y) % (10 ^ (k + 1) - 1) ∧
      writtenDecimal d ++ writtenDecimal y =
        writtenDecimal (y - x) ++ writtenDecimal r := by
  let M := (10 : ℕ) ^ (k + 1) - 1
  let r := (d + x) % M
  have placePositive : 0 < (10 : ℕ) ^ k := Nat.pow_pos (by decide)
  have hdPositive : 0 < d := Nat.lt_of_lt_of_le placePositive hd
  have hM : 0 < M := by omega
  have hBase : M + 1 = (10 : ℕ) ^ (k + 1) := by
    dsimp [M]
    rw [Nat.pow_succ]
    omega
  obtain ⟨j, hj, hUpper⟩ := affineOrbitLarge (M := M) hdPositive hdM ((d + x) / M + 2 * r) (max x cutoff)
  let B := (M + 1) ^ j
  let Q := (d * B + x) / M
  let y := (M + 1) * Q + r
  have hExponent : B = (10 : ℕ) ^ ((k + 1) * j) := by
    dsimp [B]
    rw [hBase, Nat.pow_mul]
  have rSmall : r < M := Nat.mod_lt _ hM
  have split : d * B + x = M * Q + r := by
    have h := Nat.mod_add_div (d * B + x) M
    rw [continuationRemainderOrbit] at h
    exact h.symm.trans (Nat.add_comm _ _)
  have big : j < B := Nat.lt_pow_self (by omega)
  have xSmall : x < B := Nat.lt_of_le_of_lt ((Nat.le_max_left _ _).trans hj) big
  have cutoffSmall : cutoff < B := Nat.lt_of_le_of_lt ((Nat.le_max_right _ _).trans hj) big
  have capacity : d * B + x < M * B := by
    have mulBound := Nat.mul_le_mul_right B (Nat.succ_le_of_lt (show d < M from hdM))
    rw [Nat.succ_mul] at mulBound
    omega
  have growth : cutoff < y := by
    obtain ⟨_, hLower, _, _, _⟩ :=
      continuationStep split capacity rSmall (show 1 ≤ d by omega)
    change 1 * B ≤ y - x at hLower
    simp only [Nat.one_mul] at hLower
    omega
  have yMod : (r + y) % M = ((d + x) / M + 2 * r + d * j) % M := by
    have sumEq : r + y = Q + 2 * r + M * Q := by dsimp [y]; ring
    rw [sumEq, Nat.add_mul_mod_self_left, ← Nat.mod_add_mod Q M (2 * r)]
    rw [continuationQuotientOrbit M d x j hM, Nat.mod_add_mod]
    congr 1
    omega
  have good : 10 ^ k ≤ (r + y) % M := by
    rw [yMod]
    have hPlace : M = 10 ^ k * 10 - 1 := by simp [M, Nat.pow_succ]
    have hBound := hPlace.symm.trans_le hUpper
    omega
  have split' := split
  have capacity' := capacity
  rw [hExponent] at split' capacity'
  obtain ⟨growing, word⟩ := continuationWord split' capacity' rSmall hd hAdmissible
  rw [← hBase] at growing word
  exact ⟨y, r, growth, growing, hAdmissible, rSmall, good, word⟩

#print axioms continuationStep
#print axioms continuationWord
#print axioms continuationRemainderOrbit
#print axioms continuationQuotientOrbit
#print axioms affineOrbitLarge
#print axioms largeContinuation

end DecimalStreamTerminalContinuation
