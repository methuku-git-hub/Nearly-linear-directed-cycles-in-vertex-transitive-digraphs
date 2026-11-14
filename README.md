# Nearly linear directed cycles in vertex-transitive digraphs

## Paper abstract

**Paper authors:** Bowen Li and Abhishek Methuku.

The search for Hamiltonian cycles in vertex-transitive graphs and digraphs is a classical problem at the interface of graph theory and group theory. Trotter and Erdős showed in 1978 that connected vertex-transitive digraphs need not be Hamiltonian. In light of this result, Alspach asked in 1981 whether their longest directed cycles can miss arbitrarily many vertices. Bucić, Hendrey, Mohar, Steiner and Yepremyan recently answered this question by constructing examples in which the longest directed cycle omits $(1-o(1))\log n$ vertices, and conjectured that the number omitted can be linear. We confirm their conjecture by constructing infinitely many connected vertex-transitive digraphs on $n$ vertices whose longest directed cycle omits at least $n/12$ vertices.

We also prove that every connected vertex-transitive digraph on $n$ vertices contains a directed cycle of length $n^{1-o(1)}$. The proof uses a structural theorem of Tessera and Tointon to partition the vertices into equal-sized sets of small undirected diameter. For large parts, we join short directed paths while controlling their intersections. For small parts, we use the group structure of the quotient to construct a long cycle and choose the walks replacing its edges so that the resulting cycle has no repeated vertices.

*Formalization scope:* The Lean formalization covers the near-linear cycle theorem; the paper’s construction of examples with a linear gap is outside its scope.

**Bowen Li and Abhishek Methuku**

**First publicly released: 24 October 2026**

[Manuscript snapshot](directed-cycles-lean/manuscript/source.tex) ·
[Lean proof](directed-cycles-lean/DirectedCycles/Theorem15.lean) ·
[Download](https://github.com/methuku-git-hub/Nearly-linear-directed-cycles-in-vertex-transitive-digraphs/releases/tag/v1.0.1) ·
[Verification](#verification)

Formalization of the theorem by Bowen Li and Abhishek Methuku showing that:

> For every real $\varepsilon > 0$, there exists $n_0$ such that every
> connected vertex-transitive digraph on $n \ge n_0$ vertices contains a
> simple directed cycle of length at least $n^{1-\varepsilon}$.

Digraphs are finite, have no loops or parallel arcs, and may have arcs in both
directions. Connectedness refers to the underlying undirected graph. Cycles
have distinct vertices and include the closing arc; length two is allowed.
These are the manuscript conventions. The precise Lean definitions are in
[`Basic.lean`](directed-cycles-lean/DirectedCycles/Basic.lean); the main Lean
declaration is
[`DirectedCycles.theorem_1_5`](directed-cycles-lean/DirectedCycles/Theorem15.lean).
The full proof development is in [`directed-cycles-lean/`](directed-cycles-lean).

## Manuscript version and scope

**Publication status:** This revised manuscript is not yet on arXiv. The authors
plan to upload it soon as a replacement for
[arXiv version 2](https://arxiv.org/abs/2607.05807v2).

The reference text is the [archived revised manuscript](directed-cycles-lean/manuscript/source.tex).
Its title and author order match those above. Theorem numbers and the
[manuscript correspondence](directed-cycles-lean/blueprint/manuscript-map.json)
refer to this exact snapshot, identified by SHA-256 in
[`manuscript/provenance.json`](directed-cycles-lean/manuscript/provenance.json).

The earlier public [arXiv version 2](https://arxiv.org/abs/2607.05807v2), dated
19 August 2026, is titled *Long directed cycles in vertex-transitive digraphs*
and states a lower bound of $\Omega(\sqrt n)$. The near-linear
statement certified here belongs to the revised manuscript archived above.
The certificate applies to the included Lean sources and pinned dependencies.
Release v1.0.1 adopts the new title throughout the manuscript, PDF metadata,
project documentation, and blueprint, with a fresh certificate. The Lean
proof files and mathematical manuscript text are unchanged from v1.0.0.

The scope is Theorem 1.5 and its actual proof dependencies. Theorem 1.3 and
Section 8 (the perimeter-gap construction) are outside this formalization.
The Lean proof and its manuscript correspondence are documented
in the [project README](directed-cycles-lean/README.md) and
[blueprint](directed-cycles-lean/blueprint/dependencies.json).
[Unused stronger source statements](directed-cycles-lean/blueprint/source-statements-not-used.json)
are identified separately, including the full layer bound in Lemma 6.2 and
the explicit quotient-chain assertion in Lemma 6.3.

## Verification

The [published certificate](directed-cycles-lean/verification/certificate.json)
records a successful fresh Lean kernel replay of the main theorem and its
dependency closure on **24 October 2026**. A separate
[clean rebuild](directed-cycles-lean/verification/clean-source-rebuild.json)
of the unchanged Lean project sources reproduced the constant dependency graph.
That earlier clean-build evidence is retained; the current certificate records
the fresh kernel replay after retitling.

The proof contains no `sorry` or additional mathematical axioms. Its only
foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`.
Replay uses Lean's own kernel. The certificate records the verification;
the source and pinned dependencies let readers reproduce it.

## Reproduce the verification

Install Git, Python 3, and [elan](https://github.com/leanprover/elan), with
`lean` and `lake` on your PATH. Lean 4.34.0 and all library revisions are pinned
in the project.

```sh
git clone https://github.com/methuku-git-hub/Nearly-linear-directed-cycles-in-vertex-transitive-digraphs.git
cd Nearly-linear-directed-cycles-in-vertex-transitive-digraphs
python3 scripts/check_snapshot.py
python3 scripts/reproduce.py
```

The first script checks the published files against the certified archive.
The second makes a working copy under `reproduction/` and runs the original
verification procedure:

```sh
lake exe cache get
python3 scripts/verify.py --certify
```

This builds the sources, checks the exact theorem statement and allowed
axioms, extracts the dependency closure, and runs
`lake env leanchecker --fresh --verbose DirectedCycles`. A new certificate
is written only after all checks pass. The published snapshot is preserved.

Network access is needed to obtain the pinned dependencies. A full build and
replay can require substantial time and memory; the original verification ran
on macOS arm64. The GitHub workflow checks **snapshot integrity**, rather than
performing a new kernel replay.

## Explore the proof

| Resource | Contents |
| --- | --- |
| [Detailed project README](directed-cycles-lean/README.md) | Proof route, manuscript correspondence, and verification details |
| [Dependency blueprint](directed-cycles-lean/blueprint/index.html) | Navigable import graph; download and open locally |
| [Constant dependency graph](directed-cycles-lean/verification/main-constant-closure.json) | The main theorem's actual transitive dependencies |
| [Manuscript correspondence](directed-cycles-lean/blueprint/manuscript-map.json) | Source statements and their Lean declarations |
| [Certified source archive](release/theorem-1-5-lean-certified.zip) · [SHA-256](release/SHA256SUMS) | Original source package, certificate, and evidence |

The formalization covers Theorem 1.5 and its actual dependency closure.
Proof details and the scope of the literature inputs are explained in the
project README. The blueprint's import graph includes helper modules; the
constant graph records dependencies of the proof itself.

## Credits and provenance

The mathematical paper is by **Bowen Li and Abhishek Methuku**. The Lean
development and verification tooling were produced with OpenAI Codex for
Abhishek Methuku. Lean, Mathlib, and other external dependencies retain their
own licenses.

The current certified project under `directed-cycles-lean/` matches the
archive in `release/` byte for byte. The repository's presentation and integrity
tools are maintained separately.
The [historical v1.0.0 snapshot](https://github.com/methuku-git-hub/Nearly-linear-directed-cycles-in-vertex-transitive-digraphs/tree/a8cbf7bd9fa2ed707d2a4ea9eeaf55ea18fcd971/directed-cycles-lean)
retains the previous title and original evidence. The [current release](https://github.com/methuku-git-hub/Nearly-linear-directed-cycles-in-vertex-transitive-digraphs/releases/tag/v1.0.1)
contains the retitled source package and its new certificate.
