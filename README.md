# Dolev-Yao cascade protocols in Lean 4

Lean 4 and Mathlib proofs of the theorems on cascade protocols (Theorems 1, 2 and 6) of

> D. Dolev and A. C. Yao, *On the security of public key protocols*, IEEE Transactions on
> Information Theory 29(2), 1983, pp. 198-208.
> [doi:10.1109/TIT.1983.1056650](https://doi.org/10.1109/TIT.1983.1056650)

In a two-party cascade protocol, users `X` and `Y` exchange a secret by applying public-key
encryptions `E_u` and decryptions `D_u` to it. A saboteur `Z` sees every message, can encrypt for
anyone, can decrypt only with `D_Z`, and can make other users run protocol steps on messages of its
choice. The protocol is secure if `Z` can never recover the plaintext.

## Gaps in the paper

Theorems 1, 2 and 6 are correct as stated. Formalizing them exposed these gaps in the text:

1. **Reduced words are a necessary assumption, not a convenience** (p. 200). The paper assumes "for
   convenience" that the words of a protocol are in reduced form. Theorem 1 is false without this. With
   `α₁ = E_Y` and `β₁ = E_Y D_Y D_Y`, both conditions of the theorem hold, but `β₁` acts as `D_Y` and
   the saboteur reads the plaintext. This is proved as `unreduced_balanced_and_insecure` in
   [`Examples.lean`](DolevYao1983/Examples.lean). The gap was first reported in R. B. Nogueira,
   *Verificação Formal de Protocolos Criptográficos: O Caso dos Protocolos em Cascata*, master's
   dissertation, Universidade de Brasília, 2008.
2. **The main case of Lemma 9 is not proved** (p. 206). The paper says "it can be shown" that joining
   two words cannot cancel every `E_A` and leave a `D_A`. Lemma 11 uses the same kind of step ("it is
   then easy to see"). Lemma 1, and so Theorem 1, rests on both. The corresponding step here is
   `leftE_of_dec_mem` in [`Theorem1.lean`](DolevYao1983/Theorem1.lean).
3. **The last step of Lemma 1 is not justified** (p. 206). To contradict the linkage property, a `D_A`
   must be shown to lie between two decryptions of other users with none in between. The paper does
   not say so. Y. S. Rêgo and M. Ayala-Rincón noticed this in their 2013 formalization (see
   [Earlier work](#earlier-work)). The invariant used here does not need the step.

## Results

**Theorem 1.** Security can be read off the protocol:

> A two-party cascade protocol is secure if and only if
> 1. its first message is encrypted with `E_X` or `E_Y`, and
> 2. it is balanced: every later step that decrypts with its user's key also encrypts with that
>    user's key.

```lean
theorem theorem1 (T : Protocol) (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    T.Secure x y z ↔ T.InitialCondition x y ∧ T.Balanced x y
```

**Theorem 2.** If `X` and `Y` can each decrypt some message of the protocol (it is *doubly
verified*), the protocol is insecure.

```lean
theorem theorem2 [DecidableEq U] (T : Protocol) (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x)
    (hzy : z ≠ y) (h : T.DoublyVerified x y) : ¬ T.Secure x y z
```

**Theorem 6.** An *impatient* saboteur starts conversations but does not wait to be spoken to. A
protocol is secure against it if and only if every message, in reduced form, is encrypted with `E_X`
or `E_Y`, and every reply of `Y` that decrypts with `D_Y` also encrypts with `E_Y`.

```lean
theorem theorem6 [DecidableEq U] (T : Protocol) (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x)
    (hzy : z ≠ y) :
    T.ImpatientSecure x y z ↔ T.MessagesEncrypted x y ∧ T.RepliesBalanced x y
```

## Contents

| File | Contents |
|---|---|
| [`Model.lean`](DolevYao1983/Model.lean) | The paper's definitions: protocols, messages, the saboteur's words, security, balance, doubly verified protocols, the impatient saboteur. To trust the results, read this file and the statements above. |
| [`Words.lean`](DolevYao1983/Words.lean) | General lemmas on reduced words of a free group |
| [`Theorem1.lean`](DolevYao1983/Theorem1.lean) | Theorem 1 and the paper's Lemma 1 (`lemma1`) |
| [`Theorem2.lean`](DolevYao1983/Theorem2.lean) | Theorem 2 |
| [`Theorem6.lean`](DolevYao1983/Theorem6.lean) | Theorem 6 |
| [`Examples.lean`](DolevYao1983/Examples.lean) | The attack on the paper's Example 1, a secure protocol, one that is secure only against an impatient saboteur, and the counterexample for words that are not reduced |

## The proofs

Operators are letters of Mathlib's `FreeGroup U`, so the cancellation `E_u D_u = D_u E_u = 1` and the
uniqueness of reduced forms come from Mathlib.

- **Theorem 1, secure implies 1 and 2.** If either condition fails, `Z` can build the inverse of the first
  message, one letter at a time.
- **Theorem 1, 1 and 2 imply secure.** The core is the paper's Lemma 1: the reduced form of any word `Z` can
  apply holds `D_A`, for `A ≠ Z`, only if it also holds `E_A`. The paper proves it in Appendix I
  through a *linkage property* of arbitrary words. Here the invariant is stated on reduced words
  only: cut the word at every `D_u` with `u ≠ A`; each piece that holds `D_A` must hold `E_A`.
- **Theorem 2** follows from Theorem 1 and Lemma 1, as in the paper.
- **Theorem 6** differs from the paper in two ways. The impatient saboteur of `T` is treated as the
  ordinary saboteur of `T` with every `αᵢ` emptied, so Lemma 1 applies to it directly. And in place of
  the paper's Lemma 7, the proof shows that if a reduced word and its inverse both have the
  invariant for `A`, the word has no operator of `A`, which avoids the paper's case split.

Name-stamp protocols (Theorems 3 to 5) are not formalized.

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
git = "https://github.com/lean-crypto-proofs/dolev-yao-lean"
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
