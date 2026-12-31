# Two finite-seed extension criteria for A301807

A seed consists of distinct positive integers with last term `x`. Concatenate the seed terms in decimal and separately concatenate their consecutive absolute differences. Either string may be longer. The criteria below apply when the shorter string is a prefix of the longer one and the leading string has residual `d` of length ℓ. Write `L = 10^(ℓ − 1)` and `M = 10^ℓ − 1`, and assume `L ≤ d < M`.

- **The term string is longer.** If `(10^s d + x) mod M ≥ L` for some `0 ≤ s < ℓ`, the seed has an infinite compatible extension. The first new term can be chosen beyond any bound and leaves a residual satisfying the original criterion with `s = 0`. The seed `[1, 2, 24, 71, 56, 50]` leaves residual `50`. Here `s = 0` gives remainder `1` and `s = 1` gives `55`. The term `555` yields the new difference `505` and residual `55`, since concatenating `50` and `555` gives the same string as concatenating `505` and `55`. [Lean theorem and witness](RotatedContinuation.lean)
- **The difference string is longer.** If the least nonnegative residue of `d − x` modulo `M` is at least `L`, the seed has an infinite compatible extension. A new term beyond any bound preserves the criterion on the difference side. The seed `[1, 11111112, 22234567902, 22]` has residual `34567880` and remainder `34567858`. [One-step theorem](DifferenceAhead.lean) · [Lean extension and witness](DifferenceAheadInfinite.lean)

Both theorems use the frozen compatibility predicate. The coverage claim for the lexicographically least compatible sequence remains open. The frozen target is `lean/targets/proposition/Target.lean` at commit `623dc68dbde21483af5d07697e44c6b923bfe264`. Its SHA-256 is `4e8025e2f1eb6c89b0bbd498398d59bdc0044d3085922d27159ed9e834faaf3b`. [Frozen target](https://github.com/lean4human/L4H-20261227-121921-782C-AbsoluteDifferenceDecimalStreamPermutation/blob/623dc68dbde21483af5d07697e44c6b923bfe264/lean/targets/proposition/Target.lean) · [OEIS A301807](https://oeis.org/A301807)

## Reproduce

Use Lean 4.35.0 with the pinned Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the repository root, populate the dependencies in `lean/environment` from its committed Lake manifest, then run the following. Build outputs go in a temporary directory.

```sh
repo_dir=$(pwd)
build_dir=$(mktemp -d)
cp "$repo_dir/lean/targets/proposition/Target.lean" "$build_dir/"
cp "$repo_dir"/docs/research/residual-extension/*.lean "$build_dir/"
cd "$repo_dir/lean/environment"
lake env sh -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for module in Target TerminalContinuation BalancedPrefixes InfiniteContinuation \
      RotatedContinuation DifferenceAhead DifferenceAheadInfinite; do
    lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
  leanchecker -v Target TerminalContinuation BalancedPrefixes InfiniteContinuation \
    RotatedContinuation DifferenceAhead DifferenceAheadInfinite
' replay "$build_dir"
```

## Credit and licensing

wanghuan-520 gave the original fixed-length term-side continuation criterion. The rotation argument retains that construction and uses the affine remainder orbit to recover the original criterion after one new term. jason-aelf formalized the original criterion and the connection to infinite compatibility. The three reused modules retain the original source and CC BY 4.0 notices. The new modules and this explanation are licensed CC BY 4.0. Codex (GPT-6) prepared the extensions and independently replayed the Lean modules. [Original continuation argument](https://github.com/lean4human/L4H-20261227-121921-782C-AbsoluteDifferenceDecimalStreamPermutation/issues/2#issuecomment-8185026588) · [Original Lean formalization](https://github.com/lean4human/L4H-20261227-121921-782C-AbsoluteDifferenceDecimalStreamPermutation/issues/2#issuecomment-8211515434) · [License](https://creativecommons.org/licenses/by/4.0/)
