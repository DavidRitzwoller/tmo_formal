# Theorem 4.2 · Minimax Optimality

[`TMO.minimax_optimality`](../../TMO/MinimaxOptimality.lean#L72) · [Model](../MODEL.md) · [All results](../RESULTS.md) · [Dependencies](../DEPENDENCIES.md)

Manuscript label `thm: constrained minimax lower bound`

For $0<c<1$, use the common bounds $c$ and $1/c$. The [minimax risk](../../TMO/Minimax/MinimaxRisk.lean) is the infimum, over all measurable functions of the observed matrix, of the worst-case relative root mean squared error over admissible laws. The extended integral allows infinite loss. The zero estimator bounds the minimax risk by one ([ELU P98](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P98-relative-rmse.md)).

**(i)** If $n,d,s\to\infty$ and $s\sqrt d/n\to0$ ([MinimaxRates](../../TMO/Minimax/MinimaxRates.lean)), then eventually

$$
\mathfrak M_{n,d}(s)\gtrsim
\frac{1}{\log^2(s)}\min\left\{\frac{s}{\sqrt d},1\right\}.
$$

**(ii)** Fix $0<\eta\le1$. If also $d(s/n)^2\log(n/s)\to0$ and $\log(n)/d\to0$, then eventually

$$
\mathfrak M_{n,d}(s)\gtrsim
\frac{1}{\sqrt{\log n}\,\log^2(s)}
\sup_{P\in\mathcal P_{n,d}(s)}
\left\{
\frac{|B_{n,d,P}(\underline\delta_{n,d,P}(\eta))|}{V_{n,P}}
-C\mathcal V_{n,d,P}(s,\eta)
\right\}.
$$

## Matched priors and testing

1. [Construct Gaussian laws](../../TMO/Minimax/LowerBound/MatchingModel.lean) on an even number of rows, $n$ or $n+1$, with identity outcome covariance. [Verify the model bounds](../../TMO/Minimax/LowerBound/MatchingLower.lean) after retaining $n$ rows. The [matching experiment](../../TMO/Minimax/MatchingExperiment) uses positive priors with matched moments and uniform perfect matchings ([ELU P99](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P99-matched-moments.md), [P101](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P101-matching-coefficients.md)).
2. The priors use the derivative of a Chebyshev polynomial. [Permutation orbits](../../TMO/Minimax/MatchingExperiment/Coefficients/MatchCoefficient.lean) bound the higher [Gaussian coefficients](../../TMO/Minimax/MatchingExperiment/Coefficients/MatchingChaos.lean) in the one-layer comparison ([ELU P100](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P100-permutation-coefficient.md)). [Sum the series](../../TMO/Minimax/MatchingExperiment/Coefficients/MatchingLaplace.lean) with a geometric remainder ([ELU P103](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P103-wick-series.md)).
3. [Add the residual covariance](../../TMO/Minimax/MatchingExperiment/MatchingExperiment.lean) ([ELU P106](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P106-matching-experiment.md), [P108](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P108-matching-layers.md)), [telescope over layers](../../TMO/Minimax/MatchingExperiment/MatchingLayers.lean) ([ELU P107](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P107-layer-telescoping.md)), [integrate over means and labels](../../TMO/Minimax/MatchingExperiment/Priors/MatchingDistance.lean) ([ELU P111](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P111-matching-distance.md)) and [restrict to the observed rows](../../TMO/Minimax/MatchingExperiment/RestrictedExperiment.lean) ([ELU P112](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P112-matching-restriction.md)).
4. Apply the [two-prior testing inequality](../../TMO/Minimax/LowerBound/MatchingMinimax.lean) ([ELU L11](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/L11-two-priors.md), [P113](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P113-label-testing.md)). The [choice of matching order](../../TMO/Minimax/LowerBound/MatchingConvergence.lean) yields the [lower bound in part (i)](../../TMO/Minimax/LowerBound/MinimaxLower.lean).

## Uniform bound at the endpoint

1. The [additional dimension limits](../../TMO/Minimax/UpperBound/MinimaxEndpoint.lean) imply the conditions of [Lemma 4.1(ii)](Reparametrization.md) uniformly over laws. Use [both sides of the endpoint comparison](../../TMO/Minimax/UpperBound/MinimaxScale.lean) at each law’s own endpoint.
2. [Bound the diagonal, weak and strong off-diagonal terms](../../TMO/Minimax/UpperBound/MinimaxMiss.lean) in the signed bias. [Sum over at most $s$ nonzero off-diagonal entries per row](../../TMO/Minimax/UpperBound/MinimaxAggregation.lean). [Subtract the risk rate inside the supremum](../../TMO/Minimax/UpperBound/MinimaxEnvelope.lean) and apply part (i).

## Examples

- **Main argument** [Minimax](../../examples/Minimax.lean) · [MatchingLower](../../examples/MatchingLower.lean) · [MinimaxOptimality](../../examples/MinimaxOptimality.lean)
- **Matching experiment** [MatchCoefficient](../../examples/Minimax/MatchCoefficient.lean) · [MatchingConvergence](../../examples/Minimax/MatchingConvergence.lean) · [MatchingDistance](../../examples/Minimax/MatchingDistance.lean) · [MatchingExperiment](../../examples/Minimax/MatchingExperiment.lean) · [MatchingLaplace](../../examples/Minimax/MatchingLaplace.lean) · [MatchingLayers](../../examples/Minimax/MatchingLayers.lean) · [MatchingMinimax](../../examples/Minimax/MatchingMinimax.lean) · [RestrictedExperiment](../../examples/Minimax/RestrictedExperiment.lean)
