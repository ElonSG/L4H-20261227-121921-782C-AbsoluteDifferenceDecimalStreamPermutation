/-
Source: jason-aelf, Lean4Human issue #2, comment 8211515434.
https://github.com/lean4human/L4H-20261227-121921-782C-AbsoluteDifferenceDecimalStreamPermutation/issues/2#issuecomment-8211515434
Original contributions: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
-/
import Target
import Mathlib.Tactic

namespace DecimalStream

private theorem writtenPrefix {α : Type} (f : ℕ → List α) {m n : ℕ} (h : m ≤ n) :
    (List.range m).flatMap f <+: (List.range n).flatMap f := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n _ ih =>
    rw [List.range_succ, List.flatMap_append]
    exact ih.trans ⟨_, rfl⟩

private theorem decimalNonempty (x : ℕ) : writtenDecimal x ≠ [] := by
  unfold writtenDecimal
  split
  · simp
  · rename_i nz
    simp only [ne_eq, List.reverse_eq_nil_iff]
    exact Nat.digits_ne_nil_iff_ne_zero.mpr nz

private theorem writtenLength (f : ℕ → ℕ) (n : ℕ) :
    n ≤ ((List.range n).flatMap (fun j => writtenDecimal (f j))).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have positive := List.length_pos_iff.mpr (decimalNonempty (f n))
    omega

/-- It suffices to balance the two streams at arbitrarily long finite
boundaries. In particular, a construction can start from a nonempty seed
and need only maintain balance at and after the seed. -/
theorem compatible_of_cofinal_balanced {a : ℕ → ℕ}
    (positive : ∀ i, 0 < a i) (injective : Function.Injective a)
    (balanced : ∀ k : ℕ, ∃ n ≥ k, writtenDifferences a n <+: writtenTerms a (n + 1)) :
    compatible a := by
  refine ⟨positive, injective, ?_⟩
  intro i
  obtain ⟨n, hn, balance⟩ := balanced (i + 1)
  let term := fun j => writtenDecimal (a j)
  let diff := fun j => writtenDecimal ((a j - a (j + 1)) + (a (j + 1) - a j))
  have termPrefix : writtenTerms a (i + 2) <+: writtenTerms a (n + 1) :=
    writtenPrefix term (by omega)
  have diffPrefix : writtenDifferences a (i + 1) <+: writtenDifferences a n :=
    writtenPrefix diff hn
  have termLength : i < (writtenTerms a (i + 2)).length :=
    Nat.lt_of_lt_of_le (by omega) (writtenLength a (i + 2))
  have diffLength : i < (writtenDifferences a (i + 1)).length :=
    Nat.lt_of_lt_of_le (by omega)
      (writtenLength (fun j => (a j - a (j + 1)) + (a (j + 1) - a j)) (i + 1))
  have termEqual := List.prefix_iff_getElem?.mp termPrefix i termLength
  have diffEqual := List.prefix_iff_getElem?.mp (diffPrefix.trans balance) i diffLength
  simpa only [List.getElem?_eq_getElem termLength, List.getElem?_eq_getElem diffLength] using
    termEqual.symm.trans diffEqual

/-- A residual identity for a seed, and exact word identities for every
successive pair, suffice for compatibility when each added term exceeds
all previous terms. -/
theorem compatible_of_residual_chain {a : ℕ → ℕ} {s : ℕ} (residual : ℕ → List ℕ)
    (seedPositive : ∀ i ≤ s, 0 < a i)
    (seedDistinct : ∀ i ≤ s, ∀ j ≤ s, a i = a j → i = j)
    (growth : ∀ n ≥ s, ∀ j ≤ n, a j < a (n + 1))
    (seedBalance : writtenTerms a (s + 1) = writtenDifferences a s ++ residual s)
    (step : ∀ n ≥ s,
      residual n ++ writtenDecimal (a (n + 1)) =
        writtenDecimal (a (n + 1) - a n) ++ residual (n + 1)) :
    compatible a := by
  apply compatible_of_cofinal_balanced
  · intro i
    by_cases inside : i ≤ s
    · exact seedPositive i inside
    · have bound := growth (i - 1) (by omega) 0 (by omega)
      rw [show i - 1 + 1 = i by omega] at bound
      exact (seedPositive 0 (Nat.zero_le _)).trans bound
  · intro i j equal
    rcases Nat.lt_trichotomy i j with lt | same | gt
    · by_cases inside : j ≤ s
      · exact seedDistinct i (lt.le.trans inside) j inside equal
      · have impossible := growth (j - 1) (by omega) i (by omega)
        rw [show j - 1 + 1 = j by omega] at impossible
        exact (impossible.ne equal).elim
    · exact same
    · by_cases inside : i ≤ s
      · exact seedDistinct i inside j (gt.le.trans inside) equal
      · have impossible := growth (i - 1) (by omega) j (by omega)
        rw [show i - 1 + 1 = i by omega] at impossible
        exact (impossible.ne equal.symm).elim
  · have all (n : ℕ) (hn : s ≤ n) :
        writtenTerms a (n + 1) = writtenDifferences a n ++ residual n := by
      induction n, hn using Nat.le_induction with
      | base => exact seedBalance
      | succ n hn ih =>
        have grow := growth n hn n le_rfl
        have termStep : writtenTerms a (n + 2) =
            writtenTerms a (n + 1) ++ writtenDecimal (a (n + 1)) := by
          unfold writtenTerms
          rw [List.range_succ (n := n + 1), List.flatMap_append]
          simp
        have differenceStep : writtenDifferences a (n + 1) =
            writtenDifferences a n ++ writtenDecimal (a (n + 1) - a n) := by
          unfold writtenDifferences
          rw [List.range_succ (n := n), List.flatMap_append]
          simp [Nat.sub_eq_zero_of_le grow.le]
        rw [termStep, differenceStep]
        rw [ih, List.append_assoc, step n hn,
          ← List.append_assoc]
    intro k
    exact ⟨max k s, Nat.le_max_left .., residual (max k s),
      (all (max k s) (Nat.le_max_right ..)).symm⟩

#print axioms compatible_of_cofinal_balanced
#print axioms compatible_of_residual_chain

end DecimalStream
