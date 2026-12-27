# Computational secret sharing for monotone circuits

[![Lean verification](https://github.com/Galuisss/ss-owf-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Galuisss/ss-owf-lean/actions/workflows/lean.yml)

Lean 4 proof of Theorem 1 of *Computational Secret Sharing for Monotone Circuits Implies One-Way Functions*.

The theorem equates the existence of one-way functions with efficient computational
sharing for every P-uniform polynomial-size monotone circuit family. One explicit
family suffices for necessity. The same statement holds against polynomial advice,
with uniform honest algorithms.

## Reproduce the checks

Install Elan, Git and Bash. On Linux, run the following from a fresh checkout.

```sh
git clone --branch main https://github.com/Galuisss/ss-owf-lean.git
cd ss-owf-lean
lake exe cache get
bash check.sh
```

From a source archive, run the last two commands in its root. The project uses
Lean 4.37.1 and the revisions in [lake-manifest.json](lake-manifest.json).
The cache command retrieves the Mathlib build artifacts. The [check script](check.sh)
applies a [compatibility patch](third_party/Secrets-mathlib.patch) in the local
`.lake/packages/Secrets` checkout. It updates deprecated names and removes one
redundant rewrite. Lake reports these local changes when loading the package.

The script runs `lake build --wfail` and `lake env lean -DwarningAsError=true Audit.lean`.
The audit checks every safe declaration in the `SSOWF` modules, including its dependencies.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Lean replays all
local modules. The script then exports the declarations listed by `#print axioms`
in [Audit.lean](Audit.lean) and their transitive dependencies. Lean, con-ron in
verified mode and NanoDa check that export independently.

## Theorem index

```lean
import SSOWF

#check SSOWF.R1
#print axioms SSOWF.R1
```

All names below are in the namespace `SSOWF`.

| Declaration | Content |
| --- | --- |
| [R1](SSOWF/Theorem.lean) | Theorem 1, including the uniform and nonuniform conclusions and a common witness at each prescribed depth allowance. |
| [Grid.css_mP_iff_owf](SSOWF/Grid.lean) | Both directions for P-uniform monotone circuits. |
| [Grid.css_monotoneP_implies_owf](SSOWF/Grid.lean) | Necessity for all polynomial-time predicates monotone on the entire Boolean cube. |
| [Grid.nonuniform_mP_iff_owf](SSOWF/Theorem.lean) | The equivalence with arbitrary static choice of forbidden coalitions and polynomial-length advice. |
| [Grid.linear_witness](SSOWF/Theorem.lean) | A fixed family with every input relevant and asymptotically linear size. |
| [explicit_depth](SSOWF/Result.lean) | At n ≥ 4 the binary depth is at most 2(g(n)+3)(⌊log₂ n⌋+4). The other circuit uses at most g(n)+3 pairs of AND/OR layers. |
| [binary_iff_mp](SSOWF/Grid.lean) | Agreement of the binary and layered circuit classes. |
| [linear_single_sampler](SSOWF/Main.lean) | Necessity on the diagonal with one fixed sampler and vanishing mean error. |

## Reading the proof

1. [Grid/Model](SSOWF/Grid/Model.lean) separates the security parameter and party
   count. Correctness and privacy hold for every polynomially bounded sequence of
   counts. The adversary samples before the independent dealer coins are drawn and
   keeps its tape. [Grid/Fixed](SSOWF/Grid/Fixed.lean) treats arbitrary fixed sequences
   and randomized selection with polynomial-length state in the advice model.
2. [Circuit](SSOWF/Circuit.lean) enumerates pairs of masks and constructs a monotone
   separator for the words and their complements. [Linear](SSOWF/Linear.lean) runs
   the separator on a rounded sixth root of the available size and publishes the
   selector's share in both tests. [Shallow](SSOWF/Shallow.lean) bounds the rank of
   dependencies and [Binary](SSOWF/Binary.lean) balances the gates. The number of
   binary gates divided by the party count tends to one.
3. [Gap](SSOWF/Gap.lean) and [Sampled](SSOWF/Sampled.lean) convert the finite entropy
   inequality to a bound on the prediction error of a sampled view. [Fiber](SSOWF/Fiber.lean)
   and [Game](SSOWF/Game.lean) prove the reduction using shared hash prefixes.
   [OneWay](SSOWF/OneWay.lean) and [Advice](SSOWF/Advice.lean) give a single
   length-preserving function on all input lengths. Any preimage counts as success.
4. [Yao](SSOWF/Yao.lean) proves the converse with a public table of encrypted rules,
   using a pseudorandom generator obtained from the one-way function.
   [Grid](SSOWF/Grid.lean) takes equal parameters for necessity and pairs the two
   parameters for sufficiency.

The computational proof uses the selector construction explained in Section 7.
The paper gives separate proofs for the optimized gate count of the short-tag
separator, the quantitative statistical bound and the clique restriction.

## Dependencies and acknowledgments

* Jarosław Błasiok, Jeffrey Champion, Valerio Cini, Paul Lou and Giulio Malavolta,
  [A Superpolynomial Lower Bound for Secret Sharing](https://hexagonmath.org/2612.04433v1).
  Their [Lean development](https://github.com/valeriocini/superpolynomial-secret-sharing/tree/0afb1629265b2bd8fa0063ff6da7ab46b3b2e037)
  supplies the words, `Secrets.lemma_three` and the integer parameters.
  See the [CC BY 4.0 license](third_party/Secrets-LICENSE) and the compatibility
  changes described above.
* The [cslib-frontier contributors](https://github.com/cslib-community/cslib-frontier/tree/061333a4d0af8cc65a1521ac3e6fb79d9cd52e3b)
  supply the machine model, games, linear hashing, amplification, padding and
  the one-way-function-to-generator theorem. The advice proofs adapt Samuel
  Schlesinger's reindexing and direct product reductions to an extra input.
  See the [license](third_party/cslib-frontier-LICENSE) and [notices](third_party/cslib-frontier-NOTICE).
* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf)
  is pinned to the Lean 4.37.1 release.
