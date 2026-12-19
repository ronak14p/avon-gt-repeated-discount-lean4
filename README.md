# Gaps in the patience needed for cooperation

[Manuscript](main.pdf) · [TeX source](main.tex) · [Lean entry point](Discipline.lean) · [Axiom report](lean_check.log) · [Rational verifier](verify.py) · [Verification output](verification.txt)

## Result

Players use a public countdown. An alarm restarts punishment and a clean signal advances it. The most tempting time to soften punishment is its last period. With alarm rate b during punishment, every tested player's cooperation and punishment constraints bound the same quantity

    W(k,d) = d + (1-b)d² + ... + (1-b)^(k-1) d^k.

For the aggregate lower and upper bounds x and y, feasibility is x ≤ W ≤ y. When 0 < x < y, b < 1 and bx < 1, set C = 1 + (1-b)x. The first feasible length m satisfies W(m,1) > x. The first overlap N is the least k ≥ m with W(k,y/C) ≥ x. The discount set has exactly N-m+1 connected components. Its infimum x/C is excluded.

One fixed full-support experiment on two-player action profiles realizes every positive finite count by changing one payoff. At x = y it yields infinitely many singleton components. The restriction to resetting positive integer countdowns is essential. The conclusions do not preclude other equilibrium protocols.

## Checked scope

* [Core](Discipline/Core.lean) constructs discounted values by convergence, proves Bellman uniqueness and verifies the one-shot principle on finite controlled public machines. [Players](Discipline/Players.lean) includes integrable random selections of contingent plans and the joint grim and fixed-clock tests.
* [Reset](Discipline/Reset.lean) verifies the binary machine at every countdown state, including the exact worst punishment deviation. [Copy](Discipline/Copy.lean) checks all four states of reciprocal tit-for-tat. [Applications](Discipline/Applications.lean) includes the asymmetric implementation, imperfect monitoring and aggregation over player constraints.
* [Clock](Discipline/Clock.lean) and [Spectrum](Discipline/Spectrum.lean) prove real critical roots, strict boundaries, overlap and separation. [Design](Discipline/Design.lean) implements an arbitrary first overlap. [Components](Discipline/Components.lean) proves the topological component count, any prescribed positive count and the infinite case.
* Each player faces a unilateral decision problem. The interpretation of the inputs as stage-game profiles and the choice of relevant states are modeling steps. The framework assumes observable public signals, a common discount and no additional privately observed persistent state. The formal proof of randomized sufficiency assumes integrable conditional values.
* The literature discussion, numerical examples and graphics are separate from kernel verification. The numerical script solves exact discounted linear systems and compares policy improvements to the formulas. It enumerates all pure stationary alternatives on the copying grid and the first three lengths of the two-player grid.

## Local reproduction

Use Bash, Python 3 with its standard library, Lean and Mathlib v4.33.1, Tectonic 0.17.0 with cached TeX inputs, Poppler and GNU coreutils. The Lean toolchain and package revisions are pinned. This working directory links the populated package cache at the untracked .lake/packages location. For another offline environment, supply a matching Mathlib package cache at that location. The environment script adds the local toolchain bin and user's local executable directory to the search path.

~~~sh
sha256sum -c SHA256SUMS.txt
bash reproduce.sh
~~~

The script builds with Lake offline, checks every local theorem against its axiom printout, rebuilds the rational evidence, graphics and manuscript, scans the extracted PDF and verifies the release manifest. The normalized axiom log omits timings. Raw build output goes under .lake. Run just the arithmetic and regenerate the three TeX inputs with the command below.

~~~sh
python3 verify.py
~~~

The generated graphics use integer, Fraction and fixed decimal coordinates. TeX uses a fixed epoch in UTC and deterministic mode. Byte reproduction was tested with the above local dependencies. Different TeX bundles or fonts may change PDF bytes. The SHA-256 manifest covers every deliverable except itself. The dependency cache and local build products under .lake are excluded.

## Scope of the non-overlap check

Before selecting the result, the local catalog of 84 entries and the 17 earlier research directories in the requested range were screened for title, topic and relevant manuscript language. The four game-theory catalog entries address evolutionary learning. The earlier lanes cover stability sharing, commitment, cost sharing, automation, tax competition, market fragility, compute allocation, coalitions, ownership, brokerage, futures, supply chains, capacity constraints, discrete contests, voting and search. Related wording about a stage prisoner's dilemma or public monitoring did not identify a prior result on the connected components of feasible discount sets for restarting countdowns.

The classical equilibrium principle, grim reversion, finite punishment and the knife edge for copying are benchmarks. Section 10 distinguishes the contribution from older public-monitoring and nonmonotonicity results. The search found no duplicate of the decomposition and inverse implementation in the supplied corpus. It cannot certify universal priority or rule out unpublished related work.
