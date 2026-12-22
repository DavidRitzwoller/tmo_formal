# Lemma 4.2 · Bias Approximation

[`TMO.bias_approximation`](../../TMO/BiasApproximation.lean#L42) · [Model](../MODEL.md) · [All results](../RESULTS.md) · [Dependencies](../DEPENDENCIES.md)

Manuscript label `lem: bias decomposition`

Fix $0\le\eta\le1$ and assume [`BiasRates`](../../TMO/Model/BiasRates.lean). For all sufficiently large $n,d$,

$$
\sup_{\delta\in\Delta_{n,d}(\eta)}
\left|\frac{\mathbb E[\hat V_{n,d}(\delta)-V_n]-B_{n,d}(\delta)}{V_n}\right|
\lesssim dV_n^{1+\eta}\log(V_n^{-1})+\frac{1}{\sqrt d}+\frac{s\sqrt d}{n}.
$$

The constant depends only on the model bounds and $\eta$.

## Bias decomposition

1. [Decompose the signed bias](../../TMO/Bias/Decomposition/ExactBias.lean) into the [oracle term](../../TMO/Shared/GaussianRepresentation/OracleScreen.lean) and the change in selection from estimating regression slopes. Both indicators include ties. The oracle uses centered auxiliaries and population slopes.
2. The centered covariance rows sum to zero. [Subtract the Gaussian null probability](../../TMO/Bias/Decomposition/BiasAggregation.lean) from each score. [Bound the resulting sums](../../TMO/Bias/Decomposition/BiasComponents.lean) by sparsity and absolute row sums. The [relative error bound](../../TMO/Bias/Decomposition/BiasReduction.lean) requires a uniform pairwise oracle approximation and a signed aggregate correction.

## Oracle approximation

1. [Rotate the oracle residuals](../../TMO/Shared/GaussianRepresentation/OracleRotation.lean) and apply Berry–Esseen to weighted Gaussian products ([ELU L4](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/L4-berry-esseen.md), [L5](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/L5-isserlis.md), [P45](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P45-gaussian-gram-approximation.md)). Left limits preserve both weak inequalities.
2. [Compare the means](../../TMO/Shared/Covariance/OracleScales.lean) and [both variance factors](../../TMO/Shared/Covariance/OracleParameters.lean) with their Gaussian references. The [block comparison](../../TMO/Shared/Covariance/BlockScale.lean) uses the auxiliary covariance before regression. The spatial denominator uses the uncentered correlations. The [location and log-scale bounds](../../TMO/Bias/Oracle/OracleComparison.lean) give the [oracle approximation](../../TMO/Bias/Oracle/OracleApproximation.lean) for every pair and nonnegative threshold.

## Feasible selection

1. **Projection.** Gaussian direction moments in dimension $n-1$ ([ELU L6](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/L6-muirhead-direction.md)) bound the [projection changes](../../TMO/Shared/Projection/ProjectionMoments.lean). Hölder and Cauchy–Schwarz give the [moments weighted by the primary product](../../TMO/Shared/Projection/WeightedProjection.lean).
2. **Conditioning.** [Condition on the centered primary vector](../../TMO/Shared/Screening/ConditionalSelection.lean). Express both [selection probabilities](../../TMO/Shared/Screening/ScreeningLaw.lean) using the same residual eigenvalues. [Separate the linear scale term, supported pairs and null remainder](../../TMO/Bias/Residualization/FeasibleDecomposition.lean).
3. **Scale.** [Differentiate the Gaussian likelihood](../../TMO/Bias/Residualization/ScreeningPerturbation.lean) on the fixed two-sided event ([ELU P57](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P57-gaussian-variance-sample.md), [P61](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P61-gaussian-gram-perturbation.md)). Symmetry cancels the covariance derivative at independence. Empirical centering [cancels the unrestricted linear scale term](../../TMO/Bias/Residualization/ScaleCancellation.lean). The [quadratic remainder](../../TMO/Bias/Residualization/ScaleRemainder.lean) also covers zero projected variances.
4. **Supported pairs.** Under the [rate conditions](../../TMO/Bias/Residualization/CorrectionRegime.lean), use the [weak-pair perturbation bound](../../TMO/Bias/Residualization/WeakSelection.lean) up to correlation magnitude $1/8$ and the [strong-pair Gaussian comparison](../../TMO/Bias/Residualization/StrongSelection.lean) above it, including the diagonal. Apply [sparsity and the row bound](../../TMO/Bias/Residualization/SparseSelection.lean) to the respective sums.
5. **Null pairs.** The [selection constraint](../../TMO/Bias/RarePairs/NullScreening.lean) controls the reference probability. [Compare probabilities on the good event](../../TMO/Bias/RarePairs/GaussianGramReference.lean) ([ELU P65](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P65-gaussian-gram-reference.md)). Adding $V_n\le V_n^\eta$ before [taking logarithms](../../TMO/Bias/RarePairs/RareReference.lean) covers zero probabilities ([ELU P60](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P60-variance-transport.md)). Sum the [weighted moment series](../../TMO/Bias/RarePairs/NullMoments.lean) and use a third moment [outside the neighborhood](../../TMO/Bias/RarePairs/NullOutside.lean).
6. [Sum the null remainders](../../TMO/Bias/RarePairs/NullAggregate.lean) and add the scale and supported-pair bounds. The resulting [signed correction](../../TMO/Bias/Residualization/FeasibleCorrection.lean) completes the decomposition.

**Examples** [Independent](../../examples/Independent.lean) · [Bias](../../examples/Bias.lean) · [RareReference](../../examples/RareReference.lean)
