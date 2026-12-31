# Open problems

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24241058.svg)](https://doi.org/10.5281/zenodo.24241058)

Lean-verified results in extremal combinatorics:

* [**Hypergraph transversals**](hypergraph-transversals/): bounds on transversals and on the Tuza constant of 5-uniform hypergraphs.
* [**Clique factors**](clique-factors/): the Balogh–Kostochka–Treglown conjecture for two deficient vertices and for m ≤ 4 (for r = 3 see Li–Zhang, arXiv:2612.07708), and the Hajnal–Szemerédi theorem.
* [**Type B moduli**](type-b-moduli/): real-rootedness and interlacing for Conjecture 4.13 of Ferroni–Pagaria–Vecchi.
* [**Square covering**](square-covering/): k² + 1 unit squares cannot cover a square of side greater than k (k ≥ 3).
* [**Erdős #1139**](1139/): gaps between integers with at most two prime factors.

Second come other Erdős problems ([erdosproblems.com](https://www.erdosproblems.com)) and related
open problems. Everything short of a solution lives in [`partial/`](partial/), where every item
carries exactly one label: [Proved], [Conditional on GRH], [Reduction], [Computed],
[Heuristic]/[Conjecture], or [Unreproduced] (done, but the code or logs are missing). The routes
that failed are recorded too, so nobody has to repeat them.

**Author:** Logan Eberwein, Independent Researcher, ORCID
[0009-0004-5650-9313](https://orcid.org/0009-0004-5650-9313)

## Lean-verified results

| Result | Statement | Paper | Lean |
|---|---|---|---|
| [Hypergraph transversals](hypergraph-transversals/) (not an Erdős-site problem) | θ₃,₅ = 3/10 and θ₄,₅ ≤ 46/135 < 12/35 (Henning–Yeo conjectures); Tuza constant 3/16 ≤ c₅ ≤ 46/243; 12/65 ≤ q(5) ≤ 46/243. Every listed result is proved in Lean | [degree three](papers/degree-three-hypergraphs/paper.pdf), [Tuza constant](papers/tuza-constant-five/paper.pdf) | [`hypergraph-transversals/lean/`](hypergraph-transversals/lean/) |
| [Clique factors](clique-factors/) (not an Erdős-site problem) | Balogh–Kostochka–Treglown conjecture for every r with at most two vertices of degree below (r−1)m, and for every r when m ≤ 4 (for r = 3 see Li–Zhang, arXiv:2612.07708; the case m = 4 is not yet in the paper), with a Lean formalization of the Hajnal–Szemerédi theorem. Complete Lean proof | [paper](papers/clique-factors/paper.pdf) | [`clique-factors/lean/`](clique-factors/lean/) |
| [Type B moduli](type-b-moduli/) (not an Erdős-site problem) | Conjecture 4.13 of Ferroni–Pagaria–Vecchi (real-rootedness of B_n), proved with strict interlacing and ultra-log-concavity. Complete Lean proof for the recursively defined B_n | [paper](papers/type-b-moduli/paper.pdf) | [`type-b-moduli/lean/`](type-b-moduli/lean/) |
| [Square covering](square-covering/) (Soifer's k² + 1 conjecture as listed on Open Problem Garden; not an Erdős-site problem) | Proof that k² + 1 unit squares cannot cover a square of side greater than k: new for k ≥ 5, new proofs for k = 3, 4. Lean: the theorem for all k ≥ 3, with no assumptions, standard axioms only; also S(k² + 3) = k for k = 5–9 (k = 4 and, in Lean, k ≥ 10 open) | [paper](papers/square-covering/paper.pdf) | [`square-covering/lean/`](square-covering/lean/) |
| [#1139](https://www.erdosproblems.com/1139) | A second proof (Price has priority); complete Lean proof of the formal-conjectures statement (release [1139-v2.0](https://github.com/loganeberwein/open-problems/releases/tag/1139-v2.0)) | [paper](papers/erdos-1139/paper.pdf) | [`1139/lean/`](1139/lean/) |

## Drafts not yet machine-checked

- [Transversals in 6-, 7- and 9-uniform hypergraphs of maximum degree three](papers/degree-three-seven-nine/paper.pdf): claims θ₃,₇ = 3/14 and θ₃,₉ = 1/6 (Henning–Yeo Conjectures 12 and 13 at k = 7, 9). The k = 6 bound is a new proof of a case Henning–Yeo already list as known. The k = 6 bound is verified in Lean (`six_tau_le`), which also gives θ₃,₇ ≤ 67/294. **The k = 7 and k = 9 proofs are not yet verified in Lean, and nothing here is refereed**; formalization is in progress.

## Partial results

See [`partial/README.md`](partial/README.md) for the index. It includes Erdős #1141, derived there from GRH for
Dirichlet L-functions (public Lean proof, not yet refereed); that derivation is not yet formalized, so
the result is not yet fully Lean-verified. Apart from erdos-sos-alternative-proof, a Lean-checked second proof of a
problem others solved first, nothing in partial/ claims to solve the problem it is filed under.

## AI use

The proofs were found and checked with Claude (Anthropic), and those listed as Lean-verified were formalized in Lean with Claude Code; the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author. Each folder lists its models and credits prior human and AI-assisted work.

## Layout

```
NNNN/
  README.md   statement, links, proof summary, verification status, AI use, credits
  paper/      written proof (PDF)
  lean/       standalone Lake project, if any (its own lean-toolchain and manifest)
partial/NNNN/
  README.md   labelled results, failed routes, code description
  code and logs
```

## License

Apache-2.0 (see [LICENSE](LICENSE)). Some folders contain modified third-party code;
see [NOTICE](NOTICE).
