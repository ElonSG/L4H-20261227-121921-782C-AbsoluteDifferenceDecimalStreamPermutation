/-
Source: jason-aelf, Lean4Human issue #2, comment 8211515434.
https://github.com/lean4human/L4H-20261227-121921-782C-AbsoluteDifferenceDecimalStreamPermutation/issues/2#issuecomment-8211515434
Original contributions: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
-/
import TerminalContinuation
import BalancedPrefixes

namespace DecimalStream

private structure ResidualState (k : ℕ) where
  x : ℕ
  d : ℕ
  lower : 10 ^ k ≤ d
  upper : d < 10 ^ (k + 1) - 1
  admissible : 10 ^ k ≤ (d + x) % (10 ^ (k + 1) - 1)

private def Step {k : ℕ} (cutoff : ℕ) (p q : ResidualState k) : Prop :=
  cutoff < q.x ∧ p.x < q.x ∧
    writtenDecimal p.d ++ writtenDecimal q.x =
      writtenDecimal (q.x - p.x) ++ writtenDecimal q.d

private theorem nextExists {k : ℕ} (cutoff : ℕ) (p : ResidualState k) :
    ∃ q, Step cutoff p q := by
  obtain ⟨y, r, above, grow, lower, upper, admissible, words⟩ :=
    DecimalStreamTerminalContinuation.largeContinuation k p.d p.x cutoff
      p.lower p.upper p.admissible
  exact ⟨⟨y, r, lower, upper, admissible⟩, above, grow, words⟩

/-- An admissible positive term-side residual certifies that the finite
seed agrees with a sequence satisfying the exact frozen compatibility. -/
theorem exists_compatible_extension_of_residual (seed : ℕ → ℕ) (s k d cutoff : ℕ)
    (positive : ∀ i ≤ s, 0 < seed i)
    (distinct : ∀ i ≤ s, ∀ j ≤ s, seed i = seed j → i = j)
    (bounded : ∀ i ≤ s, seed i ≤ cutoff)
    (balance : writtenTerms seed (s + 1) = writtenDifferences seed s ++ writtenDecimal d)
    (lower : 10 ^ k ≤ d) (upper : d < 10 ^ (k + 1) - 1)
    (admissible : 10 ^ k ≤ (d + seed s) % (10 ^ (k + 1) - 1)) :
    ∃ a, compatible a ∧ ∀ i ≤ s, a i = seed i := by
  let base : ResidualState k := ⟨seed s, d, lower, upper, admissible⟩
  let next (p : ResidualState k) := (nextExists cutoff p).choose
  let state : ℕ → ResidualState k := Nat.rec base (fun _ p => next p)
  let a (i : ℕ) := if i < s then seed i else (state (i - s)).x
  have stateStep (i : ℕ) : Step cutoff (state i) (state (i + 1)) :=
    (nextExists cutoff (state i)).choose_spec
  have tailStrict : StrictMono (fun j => (state j).x) :=
    strictMono_nat_of_lt_succ (fun i => (stateStep i).2.1)
  have seedEq (i : ℕ) (hi : i ≤ s) : a i = seed i := by
    rcases hi.eq_or_lt with eq | lt
    · subst i
      simp [a, state, base]
    · simp [a, lt]
  have tailEq (i : ℕ) (hi : s ≤ i) : a i = (state (i - s)).x := by
    simp [a, Nat.not_lt_of_ge hi]
  have terms : writtenTerms a (s + 1) = writtenTerms seed (s + 1) := by
    unfold writtenTerms
    apply List.flatMap_congr
    intro i hi
    rw [seedEq i (Nat.le_of_lt_succ (List.mem_range.mp hi))]
  have differences : writtenDifferences a s = writtenDifferences seed s := by
    unfold writtenDifferences
    apply List.flatMap_congr
    intro i hi
    have lt := List.mem_range.mp hi
    rw [seedEq i lt.le, seedEq (i + 1) (Nat.succ_le_of_lt lt)]
  refine ⟨a, ?_, seedEq⟩
  apply compatible_of_residual_chain (s := s) (fun n => writtenDecimal (state (n - s)).d)
  · intro i hi
    rw [seedEq i hi]
    exact positive i hi
  · intro i hi j hj equality
    exact distinct i hi j hj (by simpa only [seedEq i hi, seedEq j hj] using equality)
  · intro n hn j hj
    have nextIndex : n + 1 - s = n - s + 1 := by omega
    rw [tailEq (n + 1) (by omega), nextIndex]
    by_cases before : j ≤ s
    · rw [seedEq j before]
      exact (bounded j before).trans_lt (stateStep (n - s)).1
    · rw [tailEq j (by omega)]
      exact tailStrict (show j - s < n - s + 1 by omega)
  · rw [terms, differences]
    simpa [state, base] using balance
  · intro n hn
    have nextIndex : n + 1 - s = n - s + 1 := by omega
    rw [tailEq n hn, tailEq (n + 1) (by omega), nextIndex]
    exact (stateStep (n - s)).2.2

#print axioms exists_compatible_extension_of_residual

end DecimalStream
