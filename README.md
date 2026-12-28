# Sequency Labs Math

This repository contains mathematical manuscripts and supporting proof artifacts produced by an autoresearch agent swarm at Sequency Labs.

As part of our work on making verifiers for molecular chemistry, our human researchers are leading agent swarms to develop new theorems and conjectures that help predict and model reactions with higher accuracy and bounded error. Along the way, our swarms discover counterexamples to, and provide proofs for, open questions in computational chemistry. We then select the most promising or significant results and produce accompanying Lean formalizations and readable preprints: that is, we write the exposition and abstract ourselves at a level that should be comprehensible to a mathematics graduate student in functional (or with some extension, real/complex analysis), as well as a proof outline. However, the details of the proof are AI-generated, with linting for readability. (Note: preprint publication may lag Lean formalization.)

## Results

- **Two-sided $\varepsilon$-free semiclassical kinetic energy bounds for fermions ($d \ge 2$):** $\lvert T_{\mathrm{GC}}(\rho) - c_{\mathrm{TF}} q^{-2/d} \int \rho^{1+2/d} \rvert \le C_d \int \lvert \nabla\sqrt{\rho} \rvert^2$ for trace-class density matrices $0 \le \gamma \le 1$ with spin-summed density $\rho$. ([`lean/kinetic/`](lean/kinetic/README.md), [`preprints/kinetic/`](preprints/kinetic/main.tex))
- **Uniform and sharp semiclassical kinetic energy bounds for Slater determinants ($d \ge 2$):** uniform upper bound $T_{\mathrm{S}}(\rho) \le q^{-2/d} B(\rho) + C(d)\bigl(\int \lvert \nabla\sqrt{\rho} \rvert^2 + (q/N)^{2/3} q^{-2/d} B(\rho)\bigr)$ (dropping the $(q/N)^{2/3}$ term for $d \ge 3$), the $(1+\varepsilon)$ tolerance bound, and slowly varying density asymptotics with the $O(\lambda^{-2/d})$ rate for $d \ge 3$. ([`lean/determinant/`](lean/determinant/README.md), [`preprints/determinant/`](preprints/determinant/main.tex))
- **Next-order expansion for mixed states ($d \ge 2$):** $T(\rho_N) = B(\rho_N) + N^{1-2/d}(\beta_d P(\rho) + m_h(\rho)) + o(N^{1-2/d})$ at fixed density $\rho_N(x) = \rho(N^{-1/d} x)$, failure of the Kirzhnits $\beta_d P$ term for $(1+|x|^2)^{-d}$ and Gaussian-decay densities, the exact limit-point interval $[\frac{7}{135}, \frac{31}{135}]$ in $d=3$, and the Rajchman criterion with smooth converse. ([`lean/next-order/`](lean/next-order/README.md), [`preprints/next-order/`](preprints/next-order/main.tex))
- **Next-order equality for Slater determinants ($d \ge 2$):** $T_{\mathrm{S}}(\rho_N) = T(\rho_N) + o(N^{1-2/d})$ on $\mathbb{R}^d$ for the class $\mathcal{D}$ (including radial Gaussians, $(1+|x|^2)^{-d}$, and Gaussian-decay counterexamples), and exact equality $T_{\mathrm{S}}(\rho) = T(\rho)$ per cell for periodic densities. ([`lean/next-order/`](lean/next-order/README.md), [`preprints/next-order-determinants/`](preprints/next-order-determinants/main.tex))
- **Fourth-order term at fixed density ($d \ge 2$):** failure of any $h^4$ coefficient for radial Gaussians ($d \ge 2$, error $\ge c h^{5/2}$) and for a 3D crystal of parallel rods (error $\ge c h^{7/2}$), and validity of Hodges's $h^4 T_4$ expansion (with $O(h^5)$ remainder) for smooth positive one-variable periodic densities, for both mixed states and Slater determinants. ([`lean/next-order/`](lean/next-order/README.md), [`preprints/fourth-order/`](preprints/fourth-order/main.tex), [`preprints/fourth-order-supplement/`](preprints/fourth-order-supplement/main.tex))

## Navigating the collection

- The [`lean/`](lean/README.md) directory contains self-contained Lean 4 formalizations verified against Mathlib.
- The [`preprints/`](preprints/) directory contains LaTeX manuscripts accompanying these results.

## Methodology

We will release a blog post describing our autoresearch swarm's design, infrastructure scaling, and practical tips on creating your own autoresearch swarm. We also comment on best practices for managing the outputs of your swarm and guardrailing swarms from becoming slop cannons.
