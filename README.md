# JSP-001049: Algorithmic / Effective Mordell Conjecture

Lean 4 (`v4.34.1`) formalization of **JSP-001049** (MathDB `#332964`), proving an oracle-free partial recursive (`Partrec`) algorithm for enumerating all $L$-rational points and computing an effective projective height bound on a smooth projective curve $X / K$ of genus $g \ge 2$ over a number field $K$, together with finite extension coverage (`JSP1049.algorithmic_mordell_coverage`).

## Main Theorems (`JSP1049.lean` & `Proof.lean`)

- `JSP1049.partrec_alg`: `Partrec JSP1049.alg` on oracle-free inputs `CurveInput := ((Coeff × Coeff) × Coeff) × (ℕ × List Poly)` representing `(((q_K, emb_KL), q_L), (n, Fs_K))`.
- `JSP1049.algorithmic_mordell`: For every valid curve encoding, `alg` terminates and returns `(pts, B)` where `pts` is sound, complete, pairwise distinct modulo $L^\times$-scaling, and `B` bounds `projectiveHeight` of every point in $X(L)$.
- `JSP1049.algorithmic_mordell_coverage`: Existence of a valid `CurveInput` for any smooth projective curve $X / K$ of genus $\ge 2$ and finite extension $L / K$.

## Repository Structure

- `JSP1049/PolyArith.lean` — Computable polynomial and number field arithmetic encodings.
- `JSP1049/CanonicalBridge.lean` — Canonical divisor bigness for genus $\ge 2$ curves.
- `JSP1049/DiscBound.lean` — Effective discriminant and coefficient height bounds.
- `JSP1049/CanonCert.lean`, `CanonCertProofs.lean`, `CanonCertComplete.lean`, `CanonicalSearch.lean` — Certificate verification and `Partrec` search for canonical divisor witnesses.
- `JSP1049/VojtaCut.lean` — Invocation of OpenAI's effective Vojta solver (`OAI.NumberTheory.EffectiveVojta`).
- `JSP1049/NullstellensatzElim.lean` — Certificate-verified Nullstellensatz elimination to univariate polynomials.
- `JSP1049/RootBox.lean` — Computable root enumeration, projective deduplication, and height bounding.
- `JSP1049.lean`, `Proof.lean` — Top-level `alg`, main theorems, and axiom audit.
- `oai_lean/` — Vendored copy of [`openai/math`](https://github.com/openai/math) at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`.

## Verification

```bash
lake build JSP1049 Proof
lake env lean Proof.lean
```
