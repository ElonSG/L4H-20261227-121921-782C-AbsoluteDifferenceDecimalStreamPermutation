import TerminalContinuation
import BalancedPrefixes
import Mathlib.Data.Nat.ModEq

namespace DifferenceAhead

open DecimalStreamTerminalContinuation

def nextRemainder (M d x : ℕ) : ℕ :=
  (d + M - x % M) % M

private theorem decimalLength {k n : ℕ} (low : 10 ^ k ≤ n) (high : n < 10 ^ (k + 1)) :
    (writtenDecimal n).length = k + 1 := by
  have positive : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (10 : ℕ))) low
  rw [writtenDecimal, ite_eq_right (Nat.ne_of_gt positive), List.length_reverse]
  have lower := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr low
  have upper := (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr high
  omega

private theorem decimalAppend {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    writtenDecimal p ++ writtenDecimal q =
      writtenDecimal (q + 10 ^ (writtenDecimal q).length * p) := by
  have hTotal : 0 < q + 10 ^ (writtenDecimal q).length * p :=
    hq.trans_le (Nat.le_add_right _ _)
  simp only [writtenDecimal, ite_eq_right (Nat.ne_of_gt hp), ite_eq_right (Nat.ne_of_gt hq)]
  rw [ite_eq_right]
  · rw [List.length_reverse, ← List.reverse_append, Nat.digits_append_digits (by decide : 0 < 10)]
  · exact Nat.ne_of_gt (by simpa only [writtenDecimal, ite_eq_right (Nat.ne_of_gt hq)] using hTotal)

theorem differenceSideWord {k e d x r y : ℕ}
    (hd : 10 ^ k ≤ d) (hdM : d < 10 ^ (k + 1) - 1)
    (hr : 10 ^ k ≤ r) (hrM : r < 10 ^ (k + 1) - 1)
    (margin : 10 ^ (k + 1) * x + r ≤ 10 ^ e)
    (split : d * 10 ^ (e + 1) = (10 ^ (k + 1) - 1) * y + r + x) :
    x < y ∧ (10 : ℕ) ^ e ≤ y - x ∧
    writtenDecimal d ++ writtenDecimal (y - x) =
      writtenDecimal y ++ writtenDecimal r := by
  let M : ℕ := 10 ^ (k + 1) - 1
  let B : ℕ := 10 ^ (e + 1)
  let L : ℕ := 10 ^ e
  have hM : M + 1 = (10 : ℕ) ^ (k + 1) := by
    dsimp [M]
    have positive : 0 < (10 : ℕ) ^ (k + 1) := Nat.pow_pos (by decide)
    omega
  change d < M at hdM
  have hB : B = 10 * L := by simp [B, L, Nat.pow_succ, Nat.mul_comm]
  have hMpos : 0 < M := by omega
  have hLpos : 0 < L := Nat.pow_pos (by decide)
  change d * B = M * y + r + x at split
  change M + 1 = (10 : ℕ) ^ (k + 1) at hM
  have hyLow : x + L ≤ y := by
    by_contra! h
    have lesser := Nat.mul_lt_mul_of_pos_left h hMpos
    have minProduct := Nat.mul_le_mul_right B hd
    have identity : (10 : ℕ) ^ k * B = (M + 1) * L := by
      rw [hB, hM, Nat.pow_succ]
      ring
    have splitMul : M * (x + L) + r + x = M * L + ((M + 1) * x + r) := by ring
    rw [identity, Nat.add_mul, Nat.one_mul] at minProduct
    rw [← hM] at margin
    omega
  have hyHigh : y < B := by
    by_contra! notHigh
    have upper := Nat.mul_lt_mul_of_pos_right hdM (by positivity : 0 < B)
    have lower := Nat.mul_le_mul_left M notHigh
    omega
  have grow : x < y := by omega
  have deltaLow : L ≤ y - x := by omega
  have deltaHigh : y - x < B := (Nat.sub_le _ _).trans_lt hyHigh
  have deltaPos : 0 < y - x := hLpos.trans_le deltaLow
  have yPos : 0 < y := by omega
  have dPos : 0 < d := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (10 : ℕ))) hd
  have rPos : 0 < r := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (10 : ℕ))) hr
  have deltaLength : (writtenDecimal (y - x)).length = e + 1 := decimalLength deltaLow deltaHigh
  have rLength : (writtenDecimal r).length = k + 1 := decimalLength hr (by omega)
  refine ⟨grow, deltaLow, ?_⟩
  rw [decimalAppend dPos deltaPos, decimalAppend yPos rPos, deltaLength, rLength]
  change writtenDecimal (y - x + B * d) = writtenDecimal (r + 10 ^ (k + 1) * y)
  have equation : y - x + B * d = r + (10 : ℕ) ^ (k + 1) * y := by
    rw [Nat.mul_comm B d, split, ← hM, Nat.add_mul, Nat.one_mul]
    omega
  rw [equation]

theorem largeDifferenceSideContinuation (k d x cutoff : ℕ)
    (hd : 10 ^ k ≤ d) (hdM : d < 10 ^ (k + 1) - 1)
    (admissible : 10 ^ k ≤ nextRemainder (10 ^ (k + 1) - 1) d x) :
    ∃ y r : ℕ, cutoff < y ∧ x < y ∧
      10 ^ k ≤ r ∧ r < 10 ^ (k + 1) - 1 ∧
      10 ^ k ≤ nextRemainder (10 ^ (k + 1) - 1) r y ∧
      writtenDecimal d ++ writtenDecimal (y - x) =
        writtenDecimal y ++ writtenDecimal r := by
  let H : ℕ := 10 ^ (k + 1)
  let M : ℕ := H - 1
  let adjustment := M - x % M
  let r := nextRemainder M d x
  let m := x / M + 1
  let c := (d + adjustment) / M
  let offset := r + m + (M - c % M)
  have hPlace : 0 < (10 : ℕ) ^ k := Nat.pow_pos (by decide)
  have dPos : 0 < d := hPlace.trans_le hd
  change d < M at hdM
  have hMpos : 0 < M := by omega
  have hBase : M + 1 = H := by omega
  have rel : M = 10 ^ k * 10 - 1 := by simp [M, H, Nat.pow_succ]
  have rSmall : r < M := Nat.mod_lt _ hMpos
  have xMod : x % M < M := Nat.mod_lt _ hMpos
  have cMod : c % M < M := Nat.mod_lt _ hMpos
  have rExpand : r = (d + adjustment) % M := by
    dsimp [r, nextRemainder, adjustment]
    congr 1
    omega
  have rLow : 10 ^ k ≤ r := admissible
  let U := H * x + M + cutoff + 1
  obtain ⟨j, jLarge, orbit⟩ :=
    affineOrbitLarge (M := M) (d := M - d) (by omega) (by omega) offset (10 * U)
  have jPos : 0 < j := by dsimp [U] at jLarge; omega
  let B := (M + 1) ^ j
  let e := (k + 1) * j - 1
  let P : ℕ := 10 ^ e
  let y := (d * B - x) / M
  have big : j < B := Nat.lt_pow_self (by omega)
  have power : B = (10 : ℕ) ^ (e + 1) := by
    dsimp [B, e]
    rw [hBase]
    unfold H
    rw [← Nat.pow_mul, Nat.sub_add_cancel]
    exact Nat.mul_pos (by omega) jPos
  have relation : B = 10 * P := by rw [power, Nat.pow_succ, Nat.mul_comm]
  have hU : U ≤ P := by omega
  have dxBig : x ≤ d * B := by
    have h := Nat.le_mul_of_pos_left B dPos
    dsimp [U] at hU
    have xBound : x ≤ H * x := Nat.le_mul_of_pos_left x (by omega)
    omega
  have adjustEq : d * B + adjustment = (d * B - x) + M * m := by
    have balance : x + adjustment = M * m := by
      have dx := Nat.mod_add_div x M
      dsimp [adjustment, m]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    omega
  have rEq : (d * B - x) % M = r := by
    rw [← Nat.add_mul_mod_self_left (d * B - x) M m, ← adjustEq]
    rw [continuationRemainderOrbit, rExpand]
  have split : d * B = M * y + r + x := by
    have decomp := Nat.mod_add_div (d * B - x) M
    change (d * B - x) % M + M * y = d * B - x at decomp
    rw [rEq] at decomp
    omega
  have quotient : (y + m) % M = (c + d * j) % M := by
    have q := continuationQuotientOrbit M d adjustment j hMpos
    rw [adjustEq, Nat.add_mul_div_left _ _ hMpos] at q
    exact q
  have compare : (offset + (M - d) * j) + (c + d * j) =
      (r + m) + M * (1 + c / M + j) := by
    have canceled : (M - d) * j + d * j = M * j := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (show d ≤ M by omega)]
    have cPart : c + (M - c % M) = M + M * (c / M) := by
      have dec := Nat.mod_add_div c M
      omega
    dsimp [offset]
    calc
      _ = (r + m) + (c + (M - c % M)) + ((M - d) * j + d * j) := by ac_rfl
      _ = _ := by rw [cPart, canceled]; ring
  have hCongruence : (offset + (M - d) * j + y + m) ≡ r + m [MOD M] := by
    change (offset + (M - d) * j + y + m) % M = (r + m) % M
    rw [Nat.add_assoc (offset + (M - d) * j), Nat.add_mod, quotient, ← Nat.add_mod, compare,
      Nat.add_mul_mod_self_left]
  have hCancel := Nat.ModEq.add_right_cancel' m hCongruence
  let z := (offset + (M - d) * j) % M
  have hzy : z + y ≡ r [MOD M] :=
    ((Nat.mod_modEq _ _).add_right y).trans hCancel
  have hz : z = nextRemainder M r y := by
    have yMod : y % M < M := Nat.mod_lt _ hMpos
    have direct : (r + M - y % M) + y ≡ r [MOD M] := by
      have hsum : (r + M - y % M) + (y % M) = r + M := by omega
      calc
        _ ≡ (r + M - y % M) + y % M [MOD M] := (Nat.mod_modEq _ _).symm.add_left _
        _ = r + M := hsum
        _ ≡ r [MOD M] := by simp [Nat.ModEq]
    have same := Nat.ModEq.add_right_cancel' y (hzy.trans direct.symm)
    change z % M = (r + M - y % M) % M at same
    simpa [z, nextRemainder, Nat.mod_mod] using same
  have nextGood : 10 ^ k ≤ nextRemainder M r y := by
    rw [← hz]
    change M ≤ 2 * z at orbit
    omega
  have margin : H * x + r ≤ P := by dsimp [U] at hU; omega
  rw [power] at split
  obtain ⟨growing, low, words⟩ := differenceSideWord
    (k := k) (e := e) (y := y) hd hdM rLow rSmall margin split
  refine ⟨y, r, ?_, growing, rLow, rSmall, nextGood, words⟩
  dsimp [U] at hU
  change P ≤ y - x at low
  omega

end DifferenceAhead
