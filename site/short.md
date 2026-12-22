At a good prime `p`, the coefficient of Mathlib's elliptic-curve L-function is `p + 1 - N_p`, where `N_p` is the number of points modulo `p`. That is the main theorem here, checked by Lean 4. `y² = x³ - 432` has nine points modulo 7, so `a_7 = -1`.

- 137 declarations, 70 of them theorems, and only Lean's three standard axioms.
- For the same curve it gives infinitely many zero coefficients, and a separate argument proves the group of rational points is `ℤ/3` with rank `0`. That one goes through Fermat's Last Theorem for exponent 3.
- Claude models wrote the proofs. I built the gate that decides which ones count. My first version accepted a false statement, because a candidate file can change what a symbol means for both copies of the theorem.

It is not a proof of any case of the Birch and Swinnerton-Dyer conjecture, and none of the mathematics is new. A project called TauCeti had already proved several of the supporting lemmas, and my first search missed it.
