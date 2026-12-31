import DifferenceAhead

namespace DifferenceAhead

private theorem wordPrefix {α : Type} (f : ℕ → List α) {m n : ℕ} (h : m ≤ n) :
    (List.range m).flatMap f <+: (List.range n).flatMap f := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n _ ih =>
    rw [List.range_succ, List.flatMap_append]
    exact ih.trans ⟨_, rfl⟩

private theorem wordLength (f : ℕ → ℕ) (n : ℕ) :
    n ≤ ((List.range n).flatMap (fun j => writtenDecimal (f j))).length := by
  have available (x : ℕ) : 0 < (writtenDecimal x).length := by
    unfold writtenDecimal
    split
    · simp
    · rename_i nz
      simpa [List.length_pos_iff] using (Nat.digits_ne_nil_iff_ne_zero.mpr nz :
        Nat.digits 10 x ≠ [])
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have positive := available (f n)
    omega

private theorem compatibleFromDifferencePrefixes {a : ℕ → ℕ}
    (positive : ∀ i, 0 < a i) (injective : Function.Injective a)
    (balanced : ∀ k : ℕ, ∃ n ≥ k, writtenTerms a (n + 1) <+: writtenDifferences a n) :
    compatible a := by
  refine ⟨positive, injective, ?_⟩
  intro i
  obtain ⟨n, hn, balance⟩ := balanced (i + 1)
  let term := fun j => writtenDecimal (a j)
  let difference := fun j => writtenDecimal ((a j - a (j + 1)) + (a (j + 1) - a j))
  have termPrefix : writtenTerms a (i + 2) <+: writtenTerms a (n + 1) :=
    wordPrefix term (by omega)
  have differencePrefix : writtenDifferences a (i + 1) <+: writtenDifferences a n :=
    wordPrefix difference hn
  have termLength : i < (writtenTerms a (i + 2)).length :=
    Nat.lt_of_lt_of_le (by omega) (wordLength a (i + 2))
  have differenceLength : i < (writtenDifferences a (i + 1)).length :=
    Nat.lt_of_lt_of_le (by omega)
      (wordLength (fun j => (a j - a (j + 1)) + (a (j + 1) - a j)) (i + 1))
  have termEqual := List.prefix_iff_getElem?.mp (termPrefix.trans balance) i termLength
  have differenceEqual := List.prefix_iff_getElem?.mp differencePrefix i differenceLength
  simpa only [List.getElem?_eq_getElem termLength, List.getElem?_eq_getElem differenceLength] using
    termEqual.symm.trans differenceEqual

private structure State (k : ℕ) where
  x : ℕ
  d : ℕ
  lower : 10 ^ k ≤ d
  upper : d < 10 ^ (k + 1) - 1
  admissible : 10 ^ k ≤ nextRemainder (10 ^ (k + 1) - 1) d x

private def Step {k : ℕ} (cutoff : ℕ) (p q : State k) : Prop :=
  cutoff < q.x ∧ p.x < q.x ∧
    writtenDecimal p.d ++ writtenDecimal (q.x - p.x) =
      writtenDecimal q.x ++ writtenDecimal q.d

private theorem nextExists {k : ℕ} (cutoff : ℕ) (p : State k) :
    ∃ q, Step cutoff p q := by
  obtain ⟨y, d, above, grow, lower, upper, admissible, words⟩ :=
    largeDifferenceSideContinuation k p.d p.x cutoff p.lower p.upper p.admissible
  exact ⟨⟨y, d, lower, upper, admissible⟩, above, grow, words⟩

theorem extends_with_difference_residual (seed : ℕ → ℕ) (s k d cutoff : ℕ)
    (positive : ∀ i ≤ s, 0 < seed i)
    (distinct : ∀ i ≤ s, ∀ j ≤ s, seed i = seed j → i = j)
    (bounded : ∀ i ≤ s, seed i ≤ cutoff)
    (balance : writtenDifferences seed s = writtenTerms seed (s + 1) ++ writtenDecimal d)
    (lower : 10 ^ k ≤ d) (upper : d < 10 ^ (k + 1) - 1)
    (admissible : 10 ^ k ≤ nextRemainder (10 ^ (k + 1) - 1) d (seed s)) :
    ∃ a, compatible a ∧ ∀ i ≤ s, a i = seed i := by
  let base : State k := ⟨seed s, d, lower, upper, admissible⟩
  let next (p : State k) := (nextExists cutoff p).choose
  let state : ℕ → State k := Nat.rec base (fun _ p => next p)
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
  have growth (n : ℕ) (hn : s ≤ n) (j : ℕ) (hj : j ≤ n) : a j < a (n + 1) := by
    have nextIndex : n + 1 - s = n - s + 1 := by omega
    rw [tailEq (n + 1) (by omega), nextIndex]
    by_cases before : j ≤ s
    · rw [seedEq j before]
      exact (bounded j before).trans_lt (stateStep (n - s)).1
    · rw [tailEq j (by omega)]
      exact tailStrict (show j - s < n - s + 1 by omega)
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
  apply compatibleFromDifferencePrefixes
  · intro i
    by_cases before : i ≤ s
    · simpa only [seedEq i before] using positive i before
    · have h := growth (i - 1) (by omega) 0 (by omega)
      rw [show i - 1 + 1 = i by omega] at h
      rw [seedEq 0 (Nat.zero_le _)] at h
      exact (positive 0 (Nat.zero_le _)).trans h
  · intro i j equal
    rcases Nat.lt_trichotomy i j with before | same | after
    · by_cases seed : j ≤ s
      · exact distinct i (before.le.trans seed) j seed
          (by simpa only [seedEq i (before.le.trans seed), seedEq j seed] using equal)
      · have impossible := growth (j - 1) (by omega) i (by omega)
        rw [show j - 1 + 1 = j by omega] at impossible
        exact (impossible.ne equal).elim
    · exact same
    · by_cases seed : i ≤ s
      · exact distinct i seed j (after.le.trans seed)
          (by simpa only [seedEq i seed, seedEq j (after.le.trans seed)] using equal)
      · have impossible := growth (i - 1) (by omega) j (by omega)
        rw [show i - 1 + 1 = i by omega] at impossible
        exact (impossible.ne equal.symm).elim
  · have all (n : ℕ) (hn : s ≤ n) :
        writtenDifferences a n =
          writtenTerms a (n + 1) ++ writtenDecimal (state (n - s)).d := by
      induction n, hn using Nat.le_induction with
      | base =>
        rw [terms, differences]
        simpa [state, base] using balance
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
          rw [List.range_succ, List.flatMap_append]
          simp [Nat.sub_eq_zero_of_le grow.le]
        have transition :
            writtenDecimal (state (n - s)).d ++ writtenDecimal (a (n + 1) - a n) =
              writtenDecimal (a (n + 1)) ++ writtenDecimal (state (n + 1 - s)).d := by
          have nextIndex : n + 1 - s = n - s + 1 := by omega
          rw [tailEq n hn, tailEq (n + 1) (by omega), nextIndex]
          exact (stateStep (n - s)).2.2
        rw [differenceStep, ih, List.append_assoc, transition, ← List.append_assoc, ← termStep]
    intro k
    exact ⟨max k s, Nat.le_max_left .., writtenDecimal (state (max k s - s)).d,
      (all (max k s) (Nat.le_max_right ..)).symm⟩

def witnessSeed (i : ℕ) : ℕ :=
  [1, 11111112, 22234567902, 22][i]?.getD 0

theorem explicit_difference_side_seed :
    ∃ a, compatible a ∧ ∀ i ≤ 3, a i = witnessSeed i := by
  apply extends_with_difference_residual witnessSeed 3 7 34567880 22234567902
  · intro i hi
    interval_cases i <;> decide
  · intro i hi j hj
    interval_cases i <;> interval_cases j <;> decide
  · intro i hi
    interval_cases i <;> decide
  · decide +kernel
  · decide
  · decide
  · decide

#print axioms extends_with_difference_residual
#print axioms explicit_difference_side_seed

end DifferenceAhead
