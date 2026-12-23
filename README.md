# Sequency Labs Math

This repository contains mathematical manuscripts and supporting proof artifacts produced by an autoresearch agent swarm at Sequency Labs.

As part of our work on making verifiers for molecular chemistry, our human researchers are leading agent swarms to develop new theorems and conjectures that help predict and model reactions with higher accuracy and bounded error. Along the way, our swarms discover counterexamples to, and provide proofs for, open questions in computational chemistry. We then select the most promising or significant results and, after expert review, produce accompanying Lean formalizations and readable preprints: that is, we write the exposition and abstract ourselves at a level that should be comprehensible to a mathematics graduate student in functional (or with some extension, real/complex analysis), as well as a proof outline. However, the details of the proof are AI-generated, with linting for readability. (Note: preprint publication may lag Lean formalization.)

## Navigating the collection

- Use the [catalogue](CONTENTS.md) to browse results and their verification status.
- The [`lean/`](lean/README.md) directory contains self-contained Lean 4 formalizations verified against Mathlib.
- Preprints will be added under `preprints/` as expert review completes.

## Methodology

We will release a blog post describing our autoresearch swarm's design, infrastructure scaling, and practical tips on creating your own autoresearch swarm. We also comment on best practices for managing the outputs of your swarm and guardrailing swarms from becoming slop cannons.
