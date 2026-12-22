# Lemma 4.3 · Standard Deviation Bound

[`TMO.standard_deviation_bound`](../../TMO/StandardDeviationBound.lean#L70) · [Model](../MODEL.md) · [All results](../RESULTS.md) · [Dependencies](../DEPENDENCIES.md)

Manuscript label `lem: variance bound`

Fix $0<\eta\le1$ and assume [`BiasRates`](../MODEL.md#rates). For all sufficiently large $n,d$,

$$
\sup_{\delta\in\Delta_{n,d}(\eta)}
\frac{\sqrt{\operatorname{Var}(\hat V_{n,d}(\delta))}}{V_n}
\lesssim \mathcal V_{n,d}(s,\eta),
$$

$$
\mathcal V_{n,d}(s,\eta)=V_n^{\eta/2}
+\sqrt{dV_n^{1+\eta}\log(V_n^{-1})}
+\frac{1}{\sqrt d}+\sqrt{\frac{s\sqrt d}{n}}.
$$

## Variance decomposition

[Condition on the centered primary vector](../../TMO/Variance/VarianceReduction.lean) ([ELU P66](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P66-variance-components.md)). Total variance and the triangle inequality reduce the bound to the population oracle variance, the change in conditional mean and the expected conditional variance of the feasible estimator.

1. **Population oracle.** [Center the primary products empirically](../../TMO/Shared/GaussianRepresentation/PopulationOracle.lean) and [screen with population means and slopes](../../TMO/Variance/PopulationOracle/PopulationScreening.lean). [Expand the variance](../../TMO/Variance/PopulationOracle/PopulationVariance.lean) using joint selection probabilities. Four zero cross correlations imply independence. [Count supported pairs and cross connections](../../TMO/Variance/PopulationOracle/PopulationSupport.lean) separately ([ELU P68](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P68-pair-contractions.md)).
2. **Conditional mean.** Write both [conditional means](../../TMO/Variance/ConditionalMean/ConditionalProducts.lean) as pair averages. [Split the difference](../../TMO/Variance/ConditionalMean/ConditionalMeanTerms.lean) into three terms and apply Minkowski’s inequality with the [weighted moment bounds](../../TMO/Variance/ConditionalMean/ConditionalMeanMoments.lean).
   - [Expand the geometric mean](../../TMO/Variance/ConditionalMean/MeanScaleExpansion.lean) at unit variances. Empirical centering [cancels the unrestricted linear terms](../../TMO/Variance/ConditionalMean/MeanScaleCancellation.lean).
   - For [supported pairs](../../TMO/Variance/ConditionalMean/MeanSupportComparison.lean), use the eigenvalue lower bound off the diagonal and Berry–Esseen on the diagonal. [Count each diagonal once](../../TMO/Variance/ConditionalMean/MeanSupportBound.lean).
   - For [null pairs](../../TMO/Variance/ConditionalMean/MeanNullComparison.lean), expand at unit scale and zero correlation. Use [weighted eighth and tenth moments](../../TMO/Variance/ConditionalMean/MeanNullBound.lean) on the complement. [Sum all three bounds](../../TMO/Variance/ConditionalMean/ConditionalMeanBound.lean).
3. **Conditional variance.** Realize [both selections](../../TMO/Variance/ConditionalVariance/SelectionCovariance.lean) on one Gaussian array and [integrate out the independent residuals](../../TMO/Variance/ConditionalVariance/ConditionalSelectionCovariance.lean). The [covariance expansion](../../TMO/Variance/ConditionalVariance/ConditionalVarianceExpansion.lean) separates the centered contribution from the projection change. A [Gaussian comparison](../../TMO/Variance/ConditionalVariance/CenteredSelectionComparison.lean) ([ELU L8](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/L8-gaussian-tv.md), [P74](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P74-gaussian-array-comparison.md)) and [Wick’s formula](../../TMO/Variance/ConditionalVariance/CenteredContribution.lean) ([ELU L5](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/L5-isserlis.md)) bound the centered term using the population variance.

## Projection change

The [four contributions](../../TMO/Variance/ConditionalVariance/CovarianceClasses.lean) to the [conditional variance](../../TMO/Variance/ConditionalVariance) retain the $n^{-4}$ normalization.

### Clipping

[Clip the covariance changes](../../TMO/Variance/ConditionalVariance/Clipping/ClippedCovariance.lean) at $\min(c/64,1/128)$, retaining equality. [Weighted moments](../../TMO/Variance/ConditionalVariance/Clipping/BlockPerturbationMoments.lean) bound the [discarded terms](../../TMO/Variance/ConditionalVariance/Clipping/ClippingBound.lean) by the third powers of the original changes.

### Repeated indices

[Pair symmetry](../../TMO/Variance/ConditionalVariance/RepeatedIndices/PairSymmetries.lean) reduces the sum to diagonal, equal or reversed, and three-row terms. [Count equal pairs](../../TMO/Shared/PairSums/EqualPairBound.lean) and [supported triples](../../TMO/Shared/PairSums/SparseTriple.lean) separately.

- **Diagonal.** Compare [overlapping Gaussian blocks](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalSelection.lean) and their [covariance changes](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalChange.lean) ([ELU L9](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/L9-janson.md), [L10](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/L10-veraar.md)). Use the [clipped comparison](../../TMO/Variance/ConditionalVariance/Clipping/ClippedComparison.lean) on supported cross entries. Integrate the [second marginal bound](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalMass.lean) with the [squared weights](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/WeightedBlockSquares.lean). [Bound each term](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalTerm.lean) and [sum by row](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalAggregate.lean) to obtain the [diagonal rate](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalRate.lean).
- **Equal or reversed.** Use either [marginal probability](../../TMO/Variance/ConditionalVariance/RepeatedIndices/BlockMarginalBound.lean) at a null pair ([ELU P80](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P80-gram-block-marginals.md)). [Integrate against the primary product](../../TMO/Variance/ConditionalVariance/RepeatedIndices/EqualPairContribution.lean) and count supported entries.
- **Three rows.** At an unsupported triple the [population covariance](../../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/ThreeRowBlock.lean) is the identity. Row signs remove mixed derivatives. [Cancel the linear term](../../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/TripleLinear.lean) before taking expectations and [bound the remainder](../../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/TripleRemainder.lean). [Count excluded triples](../../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/TripleAggregate.lean), [absorb the squared logarithm](../../TMO/Variance/ConditionalVariance/ConditionalVarianceRate.lean) and [retain all four orderings](../../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/TripleRate.lean). [Combine the repeated-index bounds](../../TMO/Variance/ConditionalVariance/RepeatedIndices/RepeatedContribution.lean).

### Four distinct rows with support

1. [Restrict to four rows](../../TMO/Variance/ConditionalVariance/SupportedPairs/FourRowBlock.lean) and [check the eigenvalue bounds](../../TMO/Variance/ConditionalVariance/SupportedPairs/FourRowBounds.lean). [Change the margins at the centered cross block](../../TMO/Variance/ConditionalVariance/SupportedPairs/FourRowChange.lean), then change the cross block at the clipped margins by finite differences of tensor powers ([ELU P89](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P89-tensor-difference.md)).
2. [Integrate against the absolute primary product](../../TMO/Variance/ConditionalVariance/SupportedPairs/FourRowMoments.lean). Use [absolute and squared row sums](../../TMO/Variance/ConditionalVariance/SupportedPairs/SupportedCrossWeight.lean) and the [sparse completion bound](../../TMO/Shared/PairSums/SparseCrossRate.lean) to obtain an [aggregate bound](../../TMO/Variance/ConditionalVariance/SupportedPairs/SupportedCrossRate.lean) of order $V_n^2s\sqrt d/n$.

### Four distinct rows at null pairs

1. Verify the [covariance bounds](../../TMO/Variance/ConditionalVariance/NullPairs/NullPairGeometry.lean) and [selection probabilities](../../TMO/Variance/ConditionalVariance/NullPairs/NullFourBlock.lean). [Subtract the diagonal linear term](../../TMO/Variance/ConditionalVariance/NullPairs/NullEndpoint.lean) at both endpoints. [Bound the interactions](../../TMO/Variance/ConditionalVariance/NullPairs/NullInteraction.lean) between distinct cross entries.
2. [Sum the linear terms over all rows](../../TMO/Variance/ConditionalVariance/NullPairs/FourLinear.lean). A free row cancels by empirical centering ([ELU P96](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P96-sparse-cross-sums.md)). [Count excluded completions](../../TMO/Shared/PairSums/SparseCompletion.lean) and [sum their weights](../../TMO/Shared/PairSums/ExcludedCross.lean) to [bound the restricted terms](../../TMO/Variance/ConditionalVariance/NullPairs/FourLinearBound.lean) at the [required rate](../../TMO/Variance/ConditionalVariance/NullPairs/FourLinearRate.lean).
3. [Expand both margins at the identity](../../TMO/Variance/ConditionalVariance/NullPairs/NullMarginRemainder.lean) with the centered cross entry fixed. This yields the same linear term as the double integral in the paper. Integrate the [interaction](../../TMO/Variance/ConditionalVariance/NullPairs/NullInteractionMoments.lean) and [endpoint remainders](../../TMO/Variance/ConditionalVariance/NullPairs/NullEndpointMoments.lean). [Sum the weights](../../TMO/Variance/ConditionalVariance/NullPairs/NullWeightSums.lean) using the [four-index products](../../TMO/Shared/PairSums/QuadInteraction.lean) and [interaction averages](../../TMO/Shared/PairSums/InteractionAverage.lean) to obtain the [null-pair bound](../../TMO/Variance/ConditionalVariance/NullPairs/NullCrossRate.lean).

[Add the four contributions and the centered term](../../TMO/Variance/ConditionalVariance/ConditionalVarianceBound.lean). [Normalize by the target](../../TMO/Variance/VarianceNormalization.lean) and take the supremum on the nonempty ray from [Lemma 4.1(i)](Reparametrization.md). The comparison constant depends only on the model bounds and $\eta$.

## Examples

- **Main argument** [Independent](../../examples/Independent.lean) · [Variance](../../examples/Variance.lean)
- **Pair sums** [EqualPairBound](../../examples/Shared/EqualPairBound.lean) · [InteractionAverage](../../examples/Shared/InteractionAverage.lean) · [SparseCrossRate](../../examples/Shared/SparseCrossRate.lean) · [SparseTriple](../../examples/Shared/SparseTriple.lean)
