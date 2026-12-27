# Is the absolute-difference decimal-stream sequence a permutation of the positive integers

## Original statement

Is the lexicographically least infinite sequence of distinct positive integers whose ordinary decimal digit stream equals the stream of its successive absolute differences a permutation of the positive integers?

## Source or original work

Eric Angelini and Jean-Marc Falcoz defined the sequence. Rémy Sigrist recorded the permutation question and the later occurrence of 42 on July 4, 2018.

## Definitions and assumptions

Use ordinary decimal expansions with the most significant digit first and without leading zeros. Compare two infinite digit streams, the concatenated terms and the concatenated absolute differences of successive terms. At the first distinct position, the stream with the smaller integer term is lexicographically earlier. Every term is positive and different from all others.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Angelini and Falcoz on the decimal stream of absolute differences

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A301/A301807.seq

Paper 6b2faf58fe0c2a492ddab52a / 3 / root

SHA-256: 43d2273468f6b5be9a7cef68e8e2945e5164d81f1a77ab1530f40c8f5cae555c

OEIS A301807, revision 20, lines 5 to 8, definition and permutation question

%N A301807 Lexicographically first sequence of distinct integers whose concatenation of digits is the same as the concatenation of the digits of the absolute differences between consecutive terms.
%C A301807 This sequence might not be a permutation of A000027 (the positive numbers). After 18000 terms the smallest integer not yet present is 42. This 42 will perhaps never show.
%C A301807 From _Rémy Sigrist_, Jul 04 2018: (Start)
%C A301807 In fact, a(18420) = 42; however that this sequence is a permutation of the natural numbers remains an open question.
