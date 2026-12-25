# Dolev-Yao cascade protocols in Lean 4

A Lean 4 and Mathlib proof of Theorem 1 of

> D. Dolev and A. C. Yao, *On the security of public key protocols*, IEEE Transactions on
> Information Theory 29(2), 1983, pp. 198-208.
> [doi:10.1109/TIT.1983.1056650](https://doi.org/10.1109/TIT.1983.1056650)

In a two-party cascade protocol, users `X` and `Y` exchange a secret by applying public-key
encryptions `E_u` and decryptions `D_u` to it. A saboteur `Z` sees every message, can encrypt for
anyone, can decrypt only with `D_Z`, and can make other users run protocol steps on messages of its
choice. The protocol is secure if `Z` can never recover the plaintext. The theorem says that this
can be read off the protocol:

> A two-party cascade protocol is secure if and only if
> 1. its first message is encrypted with `E_X` or `E_Y`, and
> 2. it is balanced: every later step that decrypts with its user's key also encrypts with that
>    user's key.

```lean
theorem theorem1 (T : Protocol) (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    T.Secure x y z ↔ T.InitialCondition x y ∧ T.Balanced x y
```

## Contents

| File | Contents |
|---|---|
| [`Model.lean`](DolevYao1983/Model.lean) | Definitions 1-5 of the paper: protocols, messages, the saboteur's words, security, balance. To trust the result, read this file and the statement above. |
| [`Words.lean`](DolevYao1983/Words.lean) | General lemmas on reduced words of a free group |
| [`Theorem1.lean`](DolevYao1983/Theorem1.lean) | The proof, including the paper's Lemma 1 (`lemma1`) |
| [`Examples.lean`](DolevYao1983/Examples.lean) | The attack on the paper's Example 1, and a secure protocol |

## The proof

Operators are letters of Mathlib's `FreeGroup U`, so the cancellation `E_u D_u = D_u E_u = 1` and the
uniqueness of reduced forms come from Mathlib.

- **Secure implies 1 and 2.** If either condition fails, `Z` can build the inverse of the first
  message, one letter at a time.
- **1 and 2 imply secure.** The core is the paper's Lemma 1: the reduced form of any word `Z` can
  apply holds `D_A`, for `A ≠ Z`, only if it also holds `E_A`. The paper proves it in Appendix I
  through a *linkage property* of arbitrary words. Here the invariant is stated on reduced words
  only: cut the word at every `D_u` with `u ≠ A`; each piece that holds `D_A` must hold `E_A`.

The rest of the paper is not formalized: Theorem 2, name-stamp protocols (Section III) and the
impatient saboteur (Section IV).

## Build

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

The last command fails if any declaration uses an axiom other than `propext`, `Classical.choice` and
`Quot.sound`.

To use it in another project, add to `lakefile.toml`:

```toml
[[require]]
name = "dolev_yao"
git = "https://github.com/rodrigobnogueira/dolev-yao-lean"
rev = "main"
```

## Earlier work

The same characterization was formalized earlier in PVS, at the Universidade de Brasília, by Rodrigo
Borges Nogueira, Yuri Santos Rêgo and Mauricio Ayala-Rincón. See Y. S. Rêgo and M. Ayala-Rincón,
*Formalization in PVS of Balancing Properties Necessary for Proving Security of the Dolev-Yao Cascade
Protocol Model*, Journal of Formalized Reasoning 6(1), 2013,
[doi:10.6092/issn.1972-5787/3720](https://doi.org/10.6092/issn.1972-5787/3720).

This repository is not a port of that development. It follows the 1983 paper and was written with
knowledge of the PVS proof.

## License

[Apache 2.0](LICENSE)
