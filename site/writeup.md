# Elliptic-curve L-function coefficients at good primes, proved in Lean 4

Take the curve `y² = x³ - 432` and count its points modulo a prime `p`. Call the count `N_p`, with the point at infinity included. The numbers `a_p = p + 1 - N_p` are the coefficients of the curve's L-function, and the Birch and Swinnerton-Dyer conjecture is about how that function behaves at one point.

Lean's mathematics library, Mathlib, has had a definition of this L-function since April 2026. It is built from completions, minimal models and reduction types. I looked for a theorem that connects it to `p + 1 - N_p` and couldn't find one.

This repository proves the connection at every prime that does not divide the discriminant, and then uses it on real curves. It has 137 declarations, 70 of them theorems, and the only axioms are Lean's three standard ones. It does not prove any case of the conjecture, and none of the mathematics is new. The proofs were written by Claude models. I built the loop that decides which ones count.

## The theorem

For a Weierstrass equation with integer coefficients and a prime that does not divide its discriminant:

```lean
theorem WeierstrassCurve.LFunction_baseChange_apply_of_not_dvd
    (W₀ : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (h : ¬ (p : ℤ) ∣ W₀.Δ) :
    (W₀.baseChange ℚ).LFunction p =
      p + 1 - Nat.card (W₀.baseChange (ZMod p)).toAffine.Point
```

The left side is Mathlib's definition and the right side is a finite count. To get from one to the other, the proof shows that an integral equation with a unit discriminant is minimal with good reduction, that a change of variables keeps the number of points, and that the local factor at `p` has the coefficients the textbooks say it has. The same route gives `a_{p²}` and higher powers through the usual recursion.

## What you can do with it

- **Infinitely many zeros.** For `y² = x³ - 432`, `a_p = 0` at every prime `p ≡ 2 mod 3` except `2`. Those are the filled dots in the chart. Dirichlet's theorem, already in Mathlib, says there are infinitely many of them.
- **Two values by counting.** The curve has nine points modulo 7 and nine modulo 13, infinity included, so `a_7 = 7 + 1 - 9 = -1` and `a_13 = 13 + 1 - 9 = 5`.
- **The whole group of rational points of one curve.** `y² = x³ - 432` has exactly two rational points besides infinity, `(12, 36)` and `(12, -36)`. The group is `ℤ/3` and the rank is `0`.

That last proof goes through Fermat's Last Theorem for exponent 3. A rational point on this curve turns into a solution of `u³ + v³ = 1`, and Mathlib already knew there are only two.

## A model will change the question if you let it

If you hand a model a theorem and accept anything that compiles, it can weaken the statement, add a hypothesis or bring in an axiom. So the statement is written first with `sorry` where the proof goes, and frozen. A model attempts it, Lean compiles it, and the errors go back for another round.

The gate then restates every frozen theorem after the candidate file and closes each one with the candidate's version. That catches most edits. It did not catch all of them. In Mathlib the default natural number is `0`. A candidate file can declare a new instance that makes it `1`, and then `default = 1` compiles by `rfl` in the candidate and in the restated copy. My first version passed exactly that.

The gate now takes a fingerprint of each statement from the frozen file alone, before the candidate can touch it, and compares the two. That attack and the others I thought of are kept in [harness/tests](harness/tests) as files that must fail. Every attempt is in a [ledger](harness/ledger.jsonl).

## Check it

You need [elan](https://lean-lang.org/install/) and about 7 GB of disk. Mathlib comes prebuilt.

```
git clone https://github.com/abhaymettu/bsd-lean && cd bsd-lean
lake exe cache get
lake build
lake env lean Verify.lean
```

`Verify.lean` walks every declaration, collects the axioms under it and fails on anything other than `propext`, `Classical.choice` and `Quot.sound`. A `sorry` would show up there too. Its last line should read:

```
AUDIT: 137 declarations in BSD.* modules, 70 theorems, 0 with non-standard axioms
```

## What was already there

I checked on 2026-11-21 against Mathlib `v4.36.0` and public Lean code on GitHub. My first search missed [TauCeti](https://github.com/TauCetiProject/TauCeti), which had already proved several of the supporting lemmas, some under the same names. The credit for those is theirs. It also proves that isogenous curves share an L-function, which I don't have.

I found no earlier proof of the main theorem, the group of `y² = x³ - 432` or the vanishing coefficients. A search like that can miss things, and it already did once. If you know of one, please open an issue.

Nothing here says anything about `s = 1`, the point the conjecture is about. Mathlib doesn't yet have the analytic continuation you'd need to ask. The coefficients at the bad primes `2` and `3` of this curve are still to do, and so is the main theorem over number fields.
