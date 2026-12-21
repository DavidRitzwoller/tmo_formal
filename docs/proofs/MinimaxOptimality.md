# Theorem 4.2 · Minimax Optimality

[`TMO.minimax_optimality`](../../TMO/MinimaxOptimality.lean#L72) · [Model](../MODEL.md) · [All results](../RESULTS.md) · [Dependencies](../DEPENDENCIES.md)

Manuscript label `thm: constrained minimax lower bound`

## Statement and assumptions

The infimum ranges over measurable estimators of the full observed matrix. The class shares fixed conditioning and balance bounds. The public statement uses $0<c<1$ and upper bound $1/c$. The companion theorem allows separate bounds on either side of one.

1. Under `MinimaxRates`, $n,d,s\to\infty$ and $s\sqrt d/n\to0$. The relative minimax risk is eventually at least a positive constant times $\min(s/\sqrt d,1)/\log^2(s)$.
2. For fixed $0<\eta\le1$, add $d(s/n)^2\log(n/s)\to0$ and $\log(n)/d\to0$. A second lower bound multiplies the supremum of $|B_{n,d}(\underline\delta_{n,d}(\eta))|/V_n-C\mathcal V_{n,d}(s,\eta)$ over laws by a positive constant divided by $\sqrt{\log n}\log^2(s)$. Each law supplies its own endpoint. The rate subtraction is inside the supremum.

The lower bound uses a two-prior test on a matching experiment. The second part bounds the endpoint expression uniformly and compares it with the lower bound from the first part.

## Proof

The [dimension hypotheses](../../TMO/Minimax/MinimaxRates.lean) apply to the whole class. [Lemma 4.1(ii)](Reparametrization.md) applies to an index containing both the dimensions and the law.

### The decision problem

[MinimaxRisk](../../TMO/Minimax/MinimaxRisk.lean) gives the infimum over all measurable functions of the full observed array and the supremum over all admissible laws. ELU P98 uses the extended nonnegative integral, including estimators with infinite loss. The zero estimator bounds the minimax value by one. For the simplified estimator at a fixed threshold, square integrability identifies this definition with the relative risk in Theorem 4.1.

### Part (i) · Matched priors and testing

[MatchingModel](../../TMO/Minimax/LowerBound/MatchingModel.lean) realizes the Gaussian law for each fixed vector of means and matching weights. The common outcome factor is the identity. The unit factor has the required spectrum, sparsity and balance even after dropping one row. [MatchingLower](../../TMO/Minimax/LowerBound/MatchingLower.lean) embeds this experiment into the full class. The [matching experiment](../../TMO/Minimax/MatchingExperiment) uses the positive moment pair in ELU P99 and the uniform matching identities in P101. [MatchCoefficient](../../TMO/Minimax/MatchingExperiment/Coefficients/MatchCoefficient.lean) and [MatchingChaos](../../TMO/Minimax/MatchingExperiment/Coefficients/MatchingChaos.lean) compute the coefficients of the matching form. [MatchingLaplace](../../TMO/Minimax/MatchingExperiment/Coefficients/MatchingLaplace.lean) controls its series using the general estimates in ELU P102 and P103. [MatchingExperiment](../../TMO/Minimax/MatchingExperiment/MatchingExperiment.lean) introduces the residual covariance. [MatchingLayers](../../TMO/Minimax/MatchingExperiment/MatchingLayers.lean) telescopes over layers, [MatchingDistance](../../TMO/Minimax/MatchingExperiment/Priors/MatchingDistance.lean) integrates over means and labels, and [RestrictedExperiment](../../TMO/Minimax/MatchingExperiment/RestrictedExperiment.lean) passes to the observed rows. [MatchingMinimax](../../TMO/Minimax/LowerBound/MatchingMinimax.lean) applies the two-prior testing bound. The construction uses an ambient even size equal to n or n+1 and retains exactly n observations.

[MinimaxRates](../../TMO/Minimax/MinimaxRates.lean) separates the dimension limits from the laws. [MinimaxLower](../../TMO/Minimax/LowerBound/MinimaxLower.lean) proves part (i) with constants chosen before the arrays. It applies [MatchingConvergence](../../TMO/Minimax/LowerBound/MatchingConvergence.lean) and the integer-order bound in ELU P115 with C₁ = 4/log 2 and an amplitude that fits the common bounds. The comparison uses log²(s) exactly. The [example](../../examples/MatchingLower.lean) gives the rate when d ≤ s².

### Part (ii) · Uniform endpoint envelope

[MinimaxEndpoint](../../TMO/Minimax/UpperBound/MinimaxEndpoint.lean) proves that the two extra dimension limits imply the hypotheses of Lemma 4.1(ii) uniformly over laws. The index contains both the dimensions and an arbitrary member of the class. [MinimaxScale](../../TMO/Minimax/UpperBound/MinimaxScale.lean) applies the endpoint ratio in both directions. In particular the ideal null probability uses the lower side of the ratio in `eq: constrained minimax uniform endpoint characterization`.

[MinimaxMiss](../../TMO/Minimax/UpperBound/MinimaxMiss.lean) gives the signed decomposition, a crude absolute row bound, the weak and strong off-diagonal inequalities and the exponential diagonal inequality. [MinimaxAggregation](../../TMO/Minimax/UpperBound/MinimaxAggregation.lean) counts at most s nonzero off-diagonal entries per row. [MinimaxEnvelope](../../TMO/Minimax/UpperBound/MinimaxEnvelope.lean) combines the two bounds at root scale and subtracts the risk rate with coefficient one. It also constructs an independent member of the class for every admissible sparsity level.

### Both conclusions

[MinimaxOptimality](../../TMO/MinimaxOptimality.lean#L72) proves both parts of Theorem 4.2. The convention on comparison constants permits a common lower constant c in (0,1) and upper constant 1/c. The more general `minimax_optimality_bounds` allows separate lower and upper constants on either side of one. Only the minimax value is converted to a real number, using its finite upper bound of one. Part (ii) keeps the signed subtraction inside the supremum and uses the endpoint of each law separately. The [example](../../examples/MinimaxOptimality.lean) treats the branch where d ≥ s² and gives an explicit uniform envelope at index one.

The [cubic sample size example](../../examples/MinimaxOptimality.lean) takes n = m³, d = m² and s = m. It verifies every dimension condition for both parts, then applies part (i) where the two branches of the minimum agree.

## Relation to the manuscript

The positive prior construction computes the mass from the derivative of a Chebyshev polynomial. The one-layer comparison uses permutation orbits to bound higher coefficients in the Gaussian expansion. This replaces the alternating-cycle calculation and preserves the leading term, matched orders and geometric remainder.

## Reusable ELU inputs

[P98 · Relative minimax risk and testing](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P98-relative-rmse.md) · [P99 · Positive laws with matched higher moments](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P99-matched-moments.md) · [P100 · Permutation averages in the word basis](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P100-permutation-coefficient.md) · [P103 · Test bounds from Wick series](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P103-wick-series.md) · [P107 · Telescoping over finite product laws](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P107-layer-telescoping.md) · [L11 · Two fuzzy hypotheses in total variation](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/L11-two-priors.md) · [P101 · Uniform perfect matchings](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P101-matching-coefficients.md) · [P106 · Independent copies in flat array coordinates](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P106-matching-experiment.md) · [P108 · Sums of symmetric covariance perturbations](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P108-matching-layers.md) · [P111 · Independent random labels and auxiliary observations](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P111-matching-distance.md) · [P112 · Deleting rows and taking Gaussian marginals](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P112-matching-restriction.md) · [P113 · Testing affine means with auxiliary labels](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P113-label-testing.md)

## Checked examples

- **Main argument** [Minimax](../../examples/Minimax.lean) · [MatchingLower](../../examples/MatchingLower.lean) · [MinimaxOptimality](../../examples/MinimaxOptimality.lean)
- **Matching experiment** [MatchCoefficient](../../examples/Minimax/MatchCoefficient.lean) · [MatchingConvergence](../../examples/Minimax/MatchingConvergence.lean) · [MatchingDistance](../../examples/Minimax/MatchingDistance.lean) · [MatchingExperiment](../../examples/Minimax/MatchingExperiment.lean) · [MatchingLaplace](../../examples/Minimax/MatchingLaplace.lean) · [MatchingLayers](../../examples/Minimax/MatchingLayers.lean) · [MatchingMinimax](../../examples/Minimax/MatchingMinimax.lean) · [RestrictedExperiment](../../examples/Minimax/RestrictedExperiment.lean)
