# Erdős 33 · An improved upper bound for additive complements of the squares

[Paper and proof archive](https://doi.org/10.5281/zenodo.25636949) · [Problem statement](https://www.erdosproblems.com/33) · [Research catalogue](https://github.com/OrchestrationAI/mathematics)

The construction represents every integer $t\ge 2$ as $a+n^2$ with $a\in A$ and $n\ge 1$. Its counting function satisfies $\limsup_{X\to\infty} A(X)/\sqrt X=3145/702$. This bounds the optimum from above. Determining the optimum remains open.

## Check this repository

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Proof source](Proof33.lean) · [Scope and provenance](formalization.yaml)

With Git, elan and a Linux environment supporting bubblewrap, run the following commands from a fresh clone. The toolchain and Mathlib revision are pinned.

```sh
lake exe cache get
lake build
lake comparator
```

The repository ports the published development to Lean 4.37.1. Related modules are grouped into larger source files. The deliberate `sorry` placeholders in the challenge specify the comparison targets. The solution proves those statements from the proof source. The comparison isolates the construction, counting estimate and exact limit superior.

## Published proof guide

Start with `Squares.full_theorem_one` in `SquareComplements.lean`. The proof guide also covers the family-specific optimality and obstruction results.

## Reproduce the published proof

Download `Square_Complements_Lean_Verification.zip` from [Zenodo](https://zenodo.org/records/25636949) and extract it. With Git and elan installed, enter the directory containing `lakefile.toml` and run

```sh
lake exe cache get
lake build
lake env lean SquareComplements.lean
```

The published sources target Lean 4.29.0 and Mathlib v4.29.0. The archive is the reference version for the paper.

## Credits

**Author and contributor** · [C. M. Hong](https://github.com/cm-hong) ([ORCID](https://orcid.org/0009-0008-3012-2822))  
**Research programme** · [OrchestrationAI.com](https://OrchestrationAI.com), Abu Dhabi, UAE  
**Research assistance** · Orchestration AI, Orly AI, Anthropic and OpenAI
