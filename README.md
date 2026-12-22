# LionsC12

A machine-checked **Lean 4** formalisation of the paper

> Lukas Niebel,
> [*Lions' maximal regularity problem for divergence-form differential operators: failure at the
> ½-Hölder endpoint*](https://arxiv.org/abs/2608.11194v2), arXiv:2608.11194v2.

The two main results of the paper are proved in the paper's function spaces, with uniqueness of
the Lions variational solution: **Theorem 1.1**, the counterexample to maximal `L²`-regularity on
an interval, and **Corollary 1.2**, the counterexample on every bounded domain of every dimension.
Every other numbered statement is proved as well, by the argument of the paper: Lemma 2.1,
Propositions 3.2–3.4, Lemma 4.1, Proposition 5.1, the remark on the growth of the maximal-regularity
constant (Remark 5.2), Lemma 6.1, Propositions 6.2 and 6.3, and **Corollary 7.1**.  Two remarks:

- **Corollary 7.1** rests, in the paper, on four theorems of the literature (Dier, Haak–Ouhabaz,
  Achache–Ouhabaz, Auscher–Egert).  These are stated in Lean and *not* proved.  There are two Lean
  theorems with the conclusion of the corollary: one follows the paper and has the four cited theorems
  as explicit hypotheses; the other has no such hypothesis and is proved directly from the
  construction.
- **Remark 3.1**, a comment without a claim, has no Lean counterpart.

The development is built on [mathlib](https://github.com/leanprover-community/mathlib4) alone: the
Sobolev spaces `H¹₀`, their anti-duals, the Lions solutions and the uniqueness theorem are constructed
and proved here.  Where the formal statements or arguments are not literally those of the paper, the
difference is recorded: in summary [below](#deviations-from-the-paper), and completely in
[`DEVIATIONS.md`](DEVIATIONS.md).

- **About 21,000 lines of Lean** in 69 modules.
- **No `sorry`** and no `admit` in the library or in `Solution.lean`; `Challenge.lean`, the
  specification, ends in two deliberate `sorry`s, which `Solution.lean` replaces.
- **No custom axiom.** Every theorem of the library depends only on `propext`,
  `Classical.choice` and `Quot.sound`, and so do the two compared theorems of `Solution.lean`.
  The release gate checks this for each of the 1348 public theorems of the `LionsC12` namespace
  (private declarations, instances and generated lemmas excluded) through
  [`LionsC12/AxiomAudit.lean`](LionsC12/AxiomAudit.lean), whose inventory it compares with a
  fresh enumeration of the built library.
- **Comparator.** `Solution.lean` is checked against `Challenge.lean` by
  [Comparator](https://github.com/leanprover/comparator) with the Lean kernel and the independent
  kernels NanoDa and con-ron (`scripts/verify-comparator.sh`, also run in CI on `main` and on pull requests).
- **The Challenge statement.** [`Challenge.lean`](Challenge.lean) states Theorem 1.1 and
  Corollary 1.2 with mathlib notions and the short definitions of the statement layer, and
  [`Solution.lean`](Solution.lean) proves both from the library.
- Pinned to Lean `v4.35.0` and mathlib `v4.35.0`.

## What is proved

**Theorem 1.1** (`LionsC12.lions_counterexample_interval`, `LionsC12/Interval/Theorem.lean`).  Let
`δ > 0`, `H = L²((0,π);ℂ)`, `V = H¹₀((0,π);ℂ)`, `V' = H⁻¹((0,π);ℂ)`.  There are a bounded,
uniformly elliptic, real coefficient `𝔞` with `𝔞 ∈ C^{0,1/2}([0,1];L^∞(0,π))`,
`‖𝔞 − 1‖_{C^{0,1/2}} < δ` and `𝔞 ∉ C^{0,α}` for every `1/2 < α < 1`, a real forcing
`f ∈ C([0,1];H) ∩ L²(0,1;H)` and a real `u ∈ C([0,1];V) ∩ C¹([0,1];V') ∩ W^{1,1}(0,1;H)` with
`u(0) = 0`, which is the unique Lions variational solution of `u' + 𝒜(t)u = f`, the equation
holding in `V'` for every `t ∈ [0,1]`; moreover `u(t) ∈ D(A_H(t))` for every `t`,
`A_H(·)u(·) ∈ L¹(0,1;H) ∖ L²(0,1;H)`, and `∂ₜu ∉ L²(0,1;H)`.

**Corollary 1.2** (`LionsC12.lions_counterexample_domain`, `LionsC12/Domains/Corollary.lean`).  The
same on every bounded open `Ω ⊆ ℝ^d`, `d ≥ 1`, with the isotropic coefficient matrix
`𝔅 = 𝔟 Id_d` and the spaces `L²(Ω;ℂ)`, `H¹₀(Ω;ℂ)`, `H⁻¹(Ω;ℂ)`; the proof does not use boundedness
or connectedness, and `LionsC12.lions_counterexample_open` states it for every non-empty open set.

**The other statements.**

| Paper | Lean |
|---|---|
| Lemma 2.1 | `lemma_2_1` |
| Proposition 3.2 | `abs_a_sub_one_le`, `abs_a_sub_le` |
| Proposition 3.3 | `exists_holder_quotient_ge`, `not_holder_Linfty` |
| Proposition 3.4 | `domain_eq_H2`, `not_uniform_bound_on_D₀` |
| Lemma 4.1 | `continuous_uV`, `hasDerivAt_ofH10_uV`, `integrableOn_utH`, `not_exists_L2_rep_uV'` |
| Proposition 5.1 | `continuous_fH`, `equation_uV` |
| Remark 5.2 | `truncation_maximal_regularity`, `truncation_optimalMaxRegConstant` |
| Lemma 6.1 | `zero_extension_flux` |
| Proposition 6.2 | `line_counterexample` |
| Proposition 6.3 | `fullspace_counterexample` |
| Corollary 7.1 | `endpoint_exclusions_of_cited_theorems`, `endpoint_exclusions` |

**Lions' theorem.**  The paper cites Lions' theorem for uniqueness.  The formalisation proves it:
on real Gelfand triples (existence by Lions' projection theorem, the Lions–Magenes energy identity,
uniqueness, `LionsC12/Lions/`), and uniqueness in the paper's complex spaces by realification
(`IsLionsSol.ae_eq`, `isLionsSolution_unique`, `isLionsSolutionΩ_unique`), for every Lions solution
in the sense of the statement layer.

[`CORRESPONDENCE.md`](CORRESPONDENCE.md) maps every statement of the paper to its Lean
declarations.

## The Challenge statement

[`Challenge.lean`](Challenge.lean) is a self-contained file importing only mathlib.  It defines the
statement layer — `L2`, `H10` (the closure in `L² × L²` of the graphs of `C¹_c` functions), `val`,
`dx`, `Hm1` (the anti-dual of `H10`), the embeddings `ofL2`, `ofH10`, the form `form`, the
distributional time derivative `HasWeakDeriv`, the class `IsLionsSolution`, and their analogues
on `Ω ⊆ ℝ^d` — and states `LionsC12Challenge.lions_counterexample_interval` (Theorem 1.1) and
`LionsC12Challenge.lions_counterexample_domain` (Corollary 1.2), each ending in `sorry`.  The
docstrings of the two theorems say how each clause of the paper is read.
[`Solution.lean`](Solution.lean) repeats the statements and proves them from the library.

The definitions of `Challenge.lean` are repeated character for character in
[`LionsC12/Paper/Statement.lean`](LionsC12/Paper/Statement.lean), and the statements and docstrings
of the two theorems in `Solution.lean`; the release gate checks both identities
([`scripts/check-challenge-text.py`](scripts/check-challenge-text.py)).
[`comparator.json`](comparator.json) configures the
[Comparator](https://github.com/leanprover/comparator) check of `Solution.lean` against
`Challenge.lean` with the permitted axioms `propext`, `Quot.sound`, `Classical.choice`; it is run
by [`scripts/verify-comparator.sh`](scripts/verify-comparator.sh).

## Deviations from the paper

The complete list is [`DEVIATIONS.md`](DEVIATIONS.md).  In summary:

- **Function spaces.** Mathlib has no Sobolev spaces; `H¹₀` is the closure of `C¹_c` graphs in
  `L² × L²` with the graph norm, `H⁻¹` its anti-dual, and the Bochner spaces are mathlib's.  On
  open sets this `H¹₀` is the closure of `C_c^∞` in the space `W^{1,2}` defined by weak
  derivatives (`range_H10toW12`, `range_H10ΩtoW12Ω`).
- **Readings.** `C¹([0,1];V')` is a derivative within `[0,1]` at every point; `W^{1,1}(0,1;H)` is
  integrability with an integrable distributional derivative; "`∂ₜu ∉ L²`" says that no
  `L²`-function represents `u'`; the `C^{0,1/2}` norm is the sum of the two suprema.
- **Uniqueness** is proved under weaker hypotheses than the paper's (non-negativity of the form in
  place of coercivity).  `D(A_{0,H})` is the domain of the realisation of the form, which is
  `H² ∩ H¹₀` (`domain_one_eq_H2`).
- **Explicit constants** in place of `C`: `‖p_K‖_{V'} ≤ 6/K`, `|𝔞 − 1| ≤ ε/480`,
  `‖∂ₜu_N‖² ≥ (πε²/3072) log(N+1)`.
- **Theorems of the literature.**  Lions' uniqueness theorem and the maximal regularity of the truncated
  problems, which the paper cites, are proved.  The four theorems cited in Section 7 are stated and
  enter the paper's proof of Corollary 7.1 as hypotheses.
- **Additions.** Corollary 1.2 on every non-empty open set; Corollary 7.1 without the cited theorems;
  the exact operator norm of a form increment.
- **Routes.** The proofs follow the paper.  Two steps differ in form: in Corollary 1.2,
  `U ∈ C¹([0,1];V_Ω')` is read off from `∂ₜU = F + div(𝔟∇U)` on `Ω`, after the change of variables,
  rather than on `ℝ^d` before it; and in Section 7 the square root of `A_H(t)` comes from the
  functional calculus of the bounded operator `A_H(t)⁻¹`, since mathlib has no spectral theorem for
  unbounded operators.

## Guarantees

- **No `sorry`, no escape hatches.** The release gate [`scripts/audit.sh`](scripts/audit.sh)
  strips comments and strings from every source file of the library, `Check.lean`,
  `CheckDecls.lean` and `Solution.lean` and rejects `sorry`, `sorryAx`, `admit`, the declaration
  keywords `axiom`, `opaque`, `constant`, `unsafe`, `extern`, `partial def`, and `implemented_by`,
  `native_decide`, `lcProof`, `unsafeCast`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`.  It
  requires every module except [`LionsC12/AxiomAudit.lean`](LionsC12/AxiomAudit.lean) to be imported
  from the root module.  The library and `Solution.lean` are built with warnings as errors, and the
  library passes the Batteries linter; `Challenge.lean` must build with exactly two warnings, its
  deliberate `sorry`s.  Every tracked `.lean` file is a `module` file of at most 10,000 lines, and
  none is a symbolic link ([`scripts/check-lean-sources.py`](scripts/check-lean-sources.py)).
- **Axioms.** [`LionsC12/AxiomAudit.lean`](LionsC12/AxiomAudit.lean), generated by
  [`scripts/generate-axiom-audit.py`](scripts/generate-axiom-audit.py), prints the axioms of every
  public theorem of the `LionsC12` namespace (private declarations, instances and generated lemmas
  excluded); the gate fails unless each depends on no axiom other than `propext`,
  `Classical.choice`, `Quot.sound`, unless the *set* of reported declarations equals the checked-in
  list [`scripts/audited-declarations.txt`](scripts/audited-declarations.txt), and unless that
  inventory equals a fresh enumeration of the theorems of the built library
  (`generate-axiom-audit.py --check`).  It also prints the axioms of the two compared theorems of
  `Solution.lean` and requires the same three.
- **Comparator.** [`scripts/verify-comparator.sh`](scripts/verify-comparator.sh) runs
  [Comparator](https://github.com/leanprover/comparator) with [`comparator.json`](comparator.json):
  it builds `Challenge.lean` and `Solution.lean` in a sandbox, checks that `Solution.lean` proves
  exactly the statements of `Challenge.lean` with the permitted axioms, and replays the proofs in
  the Lean kernel and in the independent kernels NanoDa and con-ron.  It needs
  [bubblewrap](https://github.com/containers/bubblewrap) with unprivileged user namespaces.
- **Continuous integration.** [`.github/workflows/audit.yml`](.github/workflows/audit.yml) runs the
  release gate and Comparator on every push to `main` and on pull requests.
- **Release surface.** [`Check.lean`](Check.lean) is a curated tour of the statement layer and the
  principal results of each section; every `#check`ed name is on the audited list, and the file is
  elaborated with warnings as errors.
- **Non-vacuity.** The objects are explicit: the coefficient `1 + εβ`, the solution
  `ρφ + Σ y_{j,m} p_{K_{j,m}}`, the forcing `∂ₜu + 𝒜(t)u`; the Lions class contains the solution and
  uniqueness is proved for every member of it.  The negative clauses are formulated so that they
  cannot hold for a trivial reason (no representative of `u'` is square integrable).
- **Pinned toolchain.** Lean `v4.35.0` and mathlib `v4.35.0`, with every dependency revision
  recorded in [`lake-manifest.json`](lake-manifest.json).

## Building

The Lean toolchain is pinned in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.35.0`)
and every dependency revision in [`lake-manifest.json`](lake-manifest.json).  With
[elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get   # prebuilt mathlib
lake build
```

Afterwards `import LionsC12` loads the whole development.

The repository also carries a self-contained toolchain, which the release gate uses and which needs
no elan.  On Linux x86-64, [`scripts/bootstrap-lean.sh`](scripts/bootstrap-lean.sh) downloads the
official Lean `v4.35.0` release into `.toolchains/` and verifies its checksum, compiles a small
`LD_PRELOAD` library from [`scripts/proc_exe_shim.c`](scripts/proc_exe_shim.c) (for environments
without procfs), fetches the dependencies pinned in `lake-manifest.json` and downloads the mathlib
cache.  It needs `curl`, `git`, `zstd`, `flock` and a C compiler.  [`scripts/lake`](scripts/lake) and [`scripts/lean`](scripts/lean) run `lake` and `lean` of
that installation.

```bash
./scripts/bootstrap-lean.sh
```

The release gate builds the library with warnings as errors and runs the checks of
[Guarantees](#guarantees):

```bash
LEAN_NUM_THREADS=4 bash scripts/audit.sh
```

## Repository layout

```
LionsC12/               the library
  Paper/                the statement layer (the definitions of Challenge.lean)
  Spaces/               L², H¹₀, H⁻¹ and W^{1,2} on the line; the forms; time derivatives
  Lions/                Lions' theorem: real Gelfand triples, complex realification; the
                        square root of the realisation of a symmetric form
  Construction/         the definitions of the construction; existence of the cutoffs
  Modes/, Coefficient/, Solution/, Forcing/
                        §§2–5 for the explicit functions (classical derivatives)
  Interval/             §§1–5 in the paper's spaces: Theorem 1.1, Lemma 2.1, Prop. 3.4,
                        Lemma 4.1, Prop. 5.1, the growth of the maximal-regularity constant
  Transfer/             §6: zero extension, Lemma 6.1 and Prop. 6.2
  Domains/              §6: Prop. 6.3, the localisation and Corollary 1.2
  Endpoint/             §7: Corollary 7.1
  AxiomAudit.lean       the axiom report (generated)
LionsC12.lean           the root module, importing the whole library
Challenge.lean          Theorem 1.1 and Corollary 1.2 in mathlib's terms, ending in `sorry`
Solution.lean           the same theorems, proved from the library
comparator.json         the Comparator configuration
formalization.yaml      provenance, sources, process and review (formalization.yaml v0.4)
Check.lean              the release surface
CheckDecls.lean         the check that every declaration cited in the blueprint exists
CORRESPONDENCE.md       paper ↔ Lean, statement by statement
DEVIATIONS.md           every deviation from the paper
docs/MODULE_MAP.md      every module, with its content and imports (generated)
blueprint/              the Lean blueprint
home_page/              the landing page of the documentation site
scripts/                the release gate, the pinned toolchain and the Comparator check
```

## Blueprint

[`blueprint/`](blueprint/) is a Lean blueprint built with
[leanblueprint](https://github.com/PatrickMassot/leanblueprint), with one chapter per section of the
paper and one for Lions' theorem.  Each node carries the statement, the Lean declarations that
formalise it, and its dependencies; where the Lean statement or proof differs from the paper, a
paragraph **Lean form** after the node says how.  Every node has a Lean counterpart; the node of the
four theorems cited in Section 7 consists of statements only.

To build it, install `leanblueprint` (it needs a TeX distribution and Graphviz) and run
`leanblueprint web` or `leanblueprint pdf` from the repository root.  The release gate checks that
every declaration cited in the blueprint exists in the built library.  The workflow
[`.github/workflows/blueprint.yml`](.github/workflows/blueprint.yml), run on every push to `main`,
builds the blueprint (web and pdf) and the API documentation and assembles them with
[`home_page/`](home_page/) into the `documentation-site` artifact of the run; nothing is deployed.

## How this was built

The Lean code, the blueprint and the documentation were written by AI coding agents (Anthropic's
Claude models, run through Claude Code); the author of the paper supplied the paper and directed and
supervised the work.  Lean checks the proofs against the formal statements; the correspondence
between those statements and the paper is documented in [`CORRESPONDENCE.md`](CORRESPONDENCE.md) and
[`DEVIATIONS.md`](DEVIATIONS.md).  The author reviewed that the two statements of
[`Challenge.lean`](Challenge.lean) are the intended theorems.  The statements of Sections 2–7 and the
proof routes were compared with the paper by AI review passes only.  [Comparator](https://github.com/leanprover/comparator) checks
`Solution.lean` against `Challenge.lean` with the Lean kernel and the independent kernels NanoDa and
con-ron.  This is not external peer review.

## Author and citation

The formalisation accompanies the paper of [**Lukas Niebel**](https://lukasniebel.github.io).  To
cite it, use [`CITATION.cff`](CITATION.cff).

## Acknowledgements

Lukas Niebel is funded by SNSF Starting Grant TMSGI2_226018 and by the Deutsche
Forschungsgemeinschaft (DFG, German Research Foundation) under Germany's Excellence Strategy
EXC 2044/2–390685587, Mathematics Münster: Dynamics–Geometry–Structure.

## License

The Lean code in this repository is copyright 2026 Lukas Niebel and is licensed under the Apache
License 2.0; see [`LICENSE`](LICENSE).
