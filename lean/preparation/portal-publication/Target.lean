import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.Basic

def writtenDecimal (x : ℕ) : List ℕ :=
  if x = 0 then [0] else (Nat.digits 10 x).reverse

def writtenTerms (a : ℕ → ℕ) (count : ℕ) : List ℕ :=
  (List.range count).flatMap (fun i => writtenDecimal (a i))

def writtenDifferences (a : ℕ → ℕ) (count : ℕ) : List ℕ :=
  (List.range count).flatMap (fun i => writtenDecimal ((a i - a (i+1)) + (a (i+1) - a i)))

def compatible (a : ℕ → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ Function.Injective a ∧
  ∀ i, (writtenTerms a (i+2))[i]? = (writtenDifferences a (i+1))[i]?

def streamLexLE (a b : ℕ → ℕ) : Prop :=
  a = b ∨ ∃ i, (∀ j < i, a j = b j) ∧ a i < b i

def leastCompatible (a : ℕ → ℕ) : Prop :=
  compatible a ∧ ∀ b, compatible b → streamLexLE a b

def wishpool_target_prop : Prop :=
  ∃ a : ℕ → ℕ, leastCompatible a ∧ ∀ n : ℕ, 0 < n → ∃ i, a i = n

