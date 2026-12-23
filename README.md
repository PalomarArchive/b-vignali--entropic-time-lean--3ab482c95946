# Entropic time in Lorentzian geometry: regularity and discontinuities

This Lean 4 project proves fourteen theorems of B. Vignali, *Entropic time in Lorentzian geometry: regularity and discontinuities* (2026), [doi:10.5281/zenodo.25544632](https://doi.org/10.5281/zenodo.25544632). The statements follow version 2 of the article; the theorem numbers are the same in version 1. The theorems are proved on flat space-times; the article also treats curved ones. All the differences are listed in [Lean and the article](#lean-and-the-article).

## The object

Let $\rho$ be a probability density on a space-time. Among all functions $\sigma$ with values in $[0,1]$ that do not decrease along causal curves, the **entropic time** $\tau^*$ maximizes $\int\rho\,\tfrac12\ln\bigl((\partial_t\sigma)^2-|\nabla_x\sigma|^2\bigr)$, with the value $-\infty$ where $d\sigma$ is not timelike. It has a probabilistic meaning. Sample $N$ independent points of density $\rho$ and choose uniformly one of the total orders of these points compatible with causality. As $N$ grows, the rank of a point divided by $N$ concentrates on $\tau^*$.

The question is how regular $\tau^*$ is when $\rho$ is not smooth. The answer depends on the bounds on $\rho$, and in one case on the dimension $D$ of the space-time.

## The theorems

`Challenge.lean` contains all the definitions and the fourteen statements, and imports Mathlib only. `Solution.lean` proves them from the library `EntropicTime`. All names are in the namespace `EntropicTime`.

| Lean theorem | Article | What is proved |
| --- | --- | --- |
| `two_density_bounds` | Theorem 8.2 | If $0<m\le\rho\le M$, then $\tau^*$ exists, is unique, and is in $W^{1,1+e}$ for $e\le1/(3\sqrt{M/m})$, and in $W^{1,p}$ for every $p<(1+\sqrt\Lambda)/\sqrt{1+\Lambda}$, $\Lambda=M/m$; there is no singular part |
| `critical_exponent` | Corollary 8.13 | The best exponent for the contrast $M/m\le\Lambda$ is $1$ plus a quantity of order $\Lambda^{-1/2}$, with bounds on both sides |
| `two_exponential_moments` | Theorem 8.21 | Integrability of $e^{\alpha\rho^\beta}$ and $e^{\alpha\rho^{-\gamma}}$ is enough for a Sobolev entropic time when $1/\beta+1/\gamma\le2$, with constants that do not depend on the dimension |
| `no_gain_beyond_threshold` | Theorem 8.22(b) | When $1/\beta+1/\gamma>2$ no integrability better than $L^1$ is guaranteed for $d\tau^*$ |
| `ranks_not_uniform_near_jump` | Theorem 16.7 | Near a discontinuity of $\tau^*$, the ranks of a uniform total order do not converge uniformly |
| `discontinuous_entropic_time` | Theorem 11.1(b) | For every $D\ge5$, some density between two positive constants has a discontinuous entropic time, and the ranks do not converge uniformly |
| `jump_smooth_density` | Theorem 10.6 | For every $D\ge2$, a smooth density that vanishes on a null hypersurface can make $\tau^*$ jump across it, without singular part in the optimal current |
| `jump_density_bounded_below` | Theorem 10.7 | The same with a density bounded below by a positive constant |
| `weak_equation_fails_bounded_above` | Theorem 10.1 | For every $D\ge2$, the weak equation $\mathrm{div}(\rho A(d\tau^*))=0$ can fail when $\rho$ has only an upper bound |
| `weak_equation_fails_bounded_below` | Theorem 10.1 | The same when $\rho$ has only a positive lower bound |
| `ranks_converge` | Corollary 15.4 | If the Euler-Lagrange equation has a classical solution $u$, then $u=\tau^*$, and the ranks of a uniform total order converge to $u$ uniformly, at an exponential rate |
| `smoothed_leaves_converge` | Theorem 17.7, Corollary 17.9 | Under the same hypothesis, the smoothed leaves of a uniform total order converge to the level sets of $u$ in Hausdorff distance |
| `ranks_converge_poisson` | — | The ranks also converge uniformly for a Poisson process of intensity $\nu\rho\,dx$, as $\nu\to\infty$ |
| `smoothed_leaves_converge_poisson` | Theorem 17.7, Corollary 17.9 | The same as `smoothed_leaves_converge` for this Poisson process |

The last theorem is the conclusion of part (a) of Conjecture 7.1 of N. N. Al-Jiddah (doi:10.5281/zenodo.23841776) in one case only: the slab $[0,1]\times\mathbb R^d/\mathbb Z^d$ with a conformally flat metric. Indeed a density $\rho$ amounts to a constant intensity for the metric $\rho^{2/D}(dt^2-|dx|^2)$. **The existence of a classical solution, without multiplier, is a hypothesis.** Corollary 17.9 of the article proves it for smooth densities, and this proof is not formalized. In the library the hypothesis is verified for the densities that depend on $t$ only (`isTemporalSolution_of_time_density`) and, for every $D\ge2$, for an explicit density that depends on space (`RankLimit.Wave.isTemporalSolution_u`). The stage constraint of the conjecture is a consequence of the equation (`RankLimit.Wave.stage`).

## How to read the statements

* A point of the slab $[0,1]\times\mathbb R^d/\mathbb Z^d$, of dimension $D=d+1$, is `x : Fin (d + 1) → ℝ`, with the time `x 0` first. Functions on the slab are periodic functions on the covering (`Periodic`), and `box d` is the unit cube.
* `F p` is $\tfrac12\ln q(p)$ for a future timelike covector and $-\infty$ otherwise. `entropy μ (grad σ)` is $\int F(d\sigma)\,d\mu$, with values in `EReal`: the integral of the positive part minus that of the negative part.
* `IsMaximizer ρ u`: `u` is isotone and periodic, with values in $[0,1]$, and maximizes the entropy among all these functions, continuous or not. `IsEntropicTime ρ u` adds that the maximum is finite and that every maximizer is equal to `u` almost everywhere.
* `HasBounds ρ m M`: $\rho$ is a probability density with $0<m\le\rho\le M$ almost everywhere. `HasExpMoments` is the same with two exponential moments.
* `HasWeakGrad u`: the pointwise differential of `u` is integrable and is its distributional differential. `IsAbsContOnLines u`: `u` is absolutely continuous on almost every vertical line, from the value 0 to the value 1.
* `RanksDeviateAt ρ τ P j`: near `P`, the conditional probability that some normalized rank differs from `τ` by more than $\eta$ exceeds any number smaller than $1-2\eta/j$ with a probability bounded below, and its upper limit is almost surely at least $1-2\eta/j$.
* `IsJumpExample` and `IsDefectExample` gather the conclusions of the last examples, on products with a flat torus. Each field has its own comment.
* `IsCurrent T K μ b λ Y`: the vector measure $b\mu+Y\lambda$ is future causal and transports a probability to a probability. These are the competitors of the dual problem.

## Lean and the article

### For all the theorems

* The space-time is the flat slab $[0,1]\times\mathbb R^d/\mathbb Z^d$ with the metric $dt^2-|dx|^2$, or, for the two jump theorems, the product of a cylinder of length $L>4$ and of a flat torus. **Curved metrics are not covered**, while Theorems 8.2, 8.21, 16.7 and 17.7 of the article hold on curved regions.
* The entropy of the article differs from the Lean one by a constant that does not depend on $\sigma$, when $\rho\ln\rho$ is integrable (`ArticleEntropy.same_maximizers`).
* $d\sigma$ is the pointwise differential, which exists almost everywhere for an isotone function. It is the density of the absolutely continuous part of the distributional differential (`GradAC.grad_eq_ac_part`).

### Theorem by theorem

* `two_density_bounds`: the constants are those of the flat slab.
* `critical_exponent`: the exponent is defined on the slab of height 1 and period 1, over all densities of the slab. That the supremum is not attained in case of equality is not stated.
* `two_exponential_moments`: the constants are not explicit in the statement.
* `no_gain_beyond_threshold`: only part (b) of Theorem 8.22. The article works on the cylinder $[0,\tfrac12]\times\mathbb R/\tfrac12\mathbb Z$ and its products, here the slab has height 1 and period 1.
* `ranks_not_uniform_near_jump`: $\tau$ is any function between the lower and the upper limits of the entropic time. By Theorem 11.1(a) of the article, which is not formalized, there is no jump when $D\le4$, so this statement has content for $D\ge5$ only; the next theorem gives an example. If a set is not measurable, its probability is the outer probability; for a measurable neighbourhood the conditional probability is measurable up to a null set (`aemeasurable_devProb`).
* `discontinuous_entropic_time`: the density is another explicit one, and the time interval is $[0,1]$ in place of $[-2,2]$. The statement gives $W^{1,p}$ for some $p>1$, not the exact range $p<D/2$ of Proposition 11.2. Part (a) of Theorem 11.1, the continuity of $\tau^*$ for $D\le4$, is not formalized. That $\rho A(d\tau^*)$ is the optimal current is not stated.
* `jump_smooth_density`, `jump_density_bounded_below`: other explicit profiles, and $L>4$ in place of $L\ge8$. In the second one $\rho$ is in $L^p$ if and only if $p<12/11$; **the exponent $8/5$ of Theorem 10.7 is not formalized**, nor is the formula (10.1) for $\rho$ near the strip.
* `weak_equation_fails_bounded_above`, `weak_equation_fails_bounded_below`: the slab has height 1 in place of 3, and the densities are other ones. For the density with an upper bound, that its essential infimum is 0 is not stated, only $\rho>0$ almost everywhere. The defect of the equation is given by its divergence, $\tfrac13(\delta_Q-\delta_P)\otimes dy$, and not by a formula for the singular part of the optimal current.
* `ranks_converge`: Corollary 15.4 holds for every compact section and every continuous $\tau^*$. Here the section is a flat torus and **a classical solution is assumed to exist**; it is of class $C^1$ up to the faces, with timelike differential. The article gives the bound almost surely; the bound in probability is an addition. The labels $\tau_\lambda$ are not treated, only the ranks.
* `smoothed_leaves_converge`: the same hypothesis. Theorem 17.7 holds without a classical solution, with the fronts in place of the level sets. The section is the torus of period 1, the height is 1, and the auxiliary metric is $dt^2+|dx|^2$. As in the article, the boundary that defines a smoothed leaf is relative to the slab, and the smoothed field is 0 only where its denominator vanishes; the conjecture sets it to 0 as soon as one ball of radius $\varepsilon/2$ contains no point. The local volume slicing of Corollary 17.9 is not in the statement; it is in the library (`Leaves2`). That the multiplier of the conjecture vanishes is not formalized.
* `ranks_converge_poisson`, `smoothed_leaves_converge_poisson`: the same hypothesis and the same restrictions. The Poisson process is given by the first $M_\nu$ points of an independent sequence, with $M_\nu$ an independent Poisson variable; $\nu$ is the mean number of points. The library computes the Laplace functional of this process (`RankLimit.map_count_eq_poissonLaw`, `RankLimit.poissonLaw_laplace`); that it characterizes the Poisson process is classical and not formalized. The exceptional probability is at most $1/\nu$, while the article says that it tends to 0. The article does not state the first theorem.

### Not formalized

Curved metrics; existence of a maximizer for a general density; strong duality and existence of an optimal current; continuity for $D\le4$; Theorem 8.20 on typical densities; the estimates near null boundaries, except barriers on the null square of the plane, which are in the library; the size of the set of discontinuities; the convergence of the ranks when there is no classical solution.

## The library

The library contains more than what the fourteen theorems use. Its main parts are:

| Files | Content |
| --- | --- |
| `Defs` | The definitions of `Challenge.lean`, with the same text |
| `Duality`, `Trajectories`, `ArticleEntropy`, `GradAC*` | The entropy, weak duality, calibration, uniqueness |
| `Complement*` | Currents with a singular part, deficit identity and stability along given trajectories, tools |
| `Absorption`, `RisingSun`, `Sobolev*`, `Moments*`, `TwoMoments*`, `WeakGrad` | Theorems 8.2 and 8.21: periodic comparison and a rising sun lemma |
| `Laminate`, `LamReal`, `Assemble`, `Cylinder`, `Maximal`, `Sharp`, `NoGain*` | Sharp exponent (Theorem 8.12) and Theorem 8.22, by staircase laminates |
| `Profile`, `CoreTail`, `Threshold*`, `FlowSmooth` | The discontinuous example for $D\ge5$ |
| `Flow`, `Jump*`, `WeakFail*` | The examples of Section 10 |
| `Torus*` | Products of these examples with a flat torus |
| `RankJump`, `RanksNo`, `Mink*`, `Ranks*` | Ranks near a discontinuity |
| `RankSuper`, `RankGlue`, `RankFlat`, `RankDefs`, `RankVolume`, `RankProb`, `RankCoarse`, `RankConst`, `RankBoost`, `RankProfile`, `RankLower`, `RankLayer`, `RankBlocks`, `RankFrame`, `RankSlope`, `RankMean`, `RankCubes`, `RankUpper`, `RankMain` | Convergence of the ranks: volumes of order polytopes, the constant of thin slabs, lower and upper bounds |
| `RankPoisson`, `RankWave` | The Poisson version; an explicit solution that depends on space; the stage constraint |
| `Leaves*` | Smoothed leaves and local volume slicing |
| `Tilt*` | Bound on the angle of the gradient for $D=2$ (a priori estimate of Theorem 3.6) |
| `Barrier`, `NullEdge*`, `NullProfile` | Upper and lower barriers near the edge of the null square of the plane |

## Build and verification

Lean and Mathlib are pinned to **v4.36.0**. From the project root:

```sh
lake exe cache get
lake build
lake comparator
```

`lake comparator` needs Linux and `bubblewrap`. The only `sorry` are the statements of `Challenge.lean`, by convention. The proofs use the axioms `propext`, `Classical.choice` and `Quot.sound` only. To use the results, import `Solution` or `EntropicTime`, not `Challenge`: they declare the same names.

## Authorship and production

The article and this project are by Benoit Vignali, who takes responsibility for them. The Lean code and this documentation were written by an AI system (Claude Opus 5.6, Anthropic) under his direction. Other sessions of the same system compared the statements with the article. No human specialist has checked the formalization. No related formalization is recorded here; no systematic search was made.

## License

Apache-2.0. See [LICENSE](LICENSE).
