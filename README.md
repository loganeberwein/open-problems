# Open problems

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24241058.svg)](https://doi.org/10.5281/zenodo.24241058)

Proofs, partial results, verified computations and documented dead ends on open
mathematical problems, mostly Erdős problems ([erdosproblems.com](https://www.erdosproblems.com))
and other problems with cash prizes. Complete solutions live in numbered top-level
folders, named by the problem's number on erdosproblems.com. Everything short of a
solution lives in [`partial/`](partial/), where every item carries exactly one label:
[Proved], [Reduction], [Computed], [Heuristic]/[Conjecture], or [Unreproduced] (done, but the code or logs are missing). The routes that failed are
recorded too, so nobody has to repeat them.

**Author:** Logan Eberwein, Independent Researcher, ORCID
[0009-0004-5650-9313](https://orcid.org/0009-0004-5650-9313)

## Solutions

| Problem | Status | Paper | Lean |
|---|---|---|---|
| [#1139](https://www.erdosproblems.com/1139) | Proof posted; complete Lean proof of the formal-conjectures statement (release [1139-v2.0](https://github.com/loganeberwein/open-problems/releases/tag/1139-v2.0)) | [`1139/paper/`](1139/paper/) | [`1139/lean/`](1139/lean/) |
| [#1141](https://www.erdosproblems.com/1141) | 1722 is the largest good number, assuming GRH for Dirichlet L-functions (announced by Alpöge, Nov 2026; Lean-certified, not yet refereed); not machine-checked | [`1141/paper/`](1141/paper/) | none |
| [Hypergraph transversals](hypergraph-transversals/) (not an Erdős-site problem) | θ₃,₅ = 3/10 and θ₄,₅ ≤ 46/135 < 12/35 (Henning–Yeo conjectures); Tuza constant 3/16 ≤ c₅ ≤ 46/243; 12/65 ≤ q(5) ≤ 46/243. Every listed result is proved in Lean | [degree three](papers/degree-three-hypergraphs/paper.pdf), [Tuza constant](papers/tuza-constant-five/paper.pdf) | [`hypergraph-transversals/lean/`](hypergraph-transversals/lean/) |
| [Clique factors](clique-factors/) (not an Erdős-site problem) | Exact case of the Balogh–Kostochka–Treglown conjecture for every r (at most one vertex of degree below (r−1)m), with a Lean formalization of the Hajnal–Szemerédi theorem. Complete Lean proof | [paper](papers/clique-factors/paper.pdf) | [`clique-factors/lean/`](clique-factors/lean/) |
| [Type B moduli](type-b-moduli/) (not an Erdős-site problem) | Conjecture 4.13 of Ferroni–Pagaria–Vecchi: real-rootedness and interlacing of B_n, with ultra-log-concavity. Complete Lean proof for the recursively defined B_n | [paper](papers/type-b-moduli/paper.pdf) | [`type-b-moduli/lean/`](type-b-moduli/lean/) |
| [Square covering](square-covering/) (Soifer's k² + 1 conjecture as listed on Open Problem Garden; not an Erdős-site problem) | **Claimed** proof that k² + 1 unit squares cannot cover a square of side greater than k: new for k ≥ 5, new proofs for k = 3, 4. Lean: the theorem for all k ≥ 3, with no assumptions, standard axioms only | [`square-covering/proof.pdf`](square-covering/proof.pdf) | [`square-covering/lean/`](square-covering/lean/) |

## Partial results

See [`partial/README.md`](partial/README.md) for the index: 35 folders so far, including
the Althöfer Collatz-variant prizes. Apart from one AI-checked note (`erdos-sos-alternative-proof`), nothing in `partial/` claims to solve the problem it
is filed under.

## AI use

AI tools (Claude, ChatGPT, Claude Code) are used as tools, not authors. Each folder
states exactly how they were used for that problem, and credits prior human and
AI-assisted work.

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
