# Lemma 4.3 · Standard Deviation Bound

[`TMO.standard_deviation_bound`](../../TMO/StandardDeviationBound.lean#L70) · [Model](../MODEL.md) · [All results](../RESULTS.md) · [Dependencies](../DEPENDENCIES.md)

Manuscript label `lem: variance bound`

## Statement and assumptions

Fix $0<\eta\le1$ and suppose `BiasRates` holds. The supremum of the actual estimator's standard deviation divided by $V_n$ is eventually bounded by a common constant times

$$
\mathcal V_{n,d}(s,\eta)=V_n^{\eta/2}+
\sqrt{dV_n^{1+\eta}\log(V_n^{-1})}+
\frac{1}{\sqrt d}+\sqrt{\frac{s\sqrt d}{n}}.
$$

Apply total variance conditionally on the centered primary vector. The three inputs are the population oracle variance, the change in the conditional mean and the expected conditional variance of the feasible estimator.

## Proof

The four covariance classes are clipping, repeated indices, distinct pairs with support and distinct null pairs. Each has a separate directory under [conditional variance](../../TMO/Variance/ConditionalVariance).

### Variance decomposition and the population oracle

[PopulationOracle](../../TMO/Shared/GaussianRepresentation/PopulationOracle.lean) uses population means and slopes for the auxiliary array. The primary products retain empirical centering. [PopulationScreening](../../TMO/Variance/PopulationOracle/PopulationScreening.lean) obtains the screening probability under the original spatial matrix. [VarianceReduction](../../TMO/Variance/VarianceReduction.lean) follows `eq: variance component reduction` by applying total variance to both statistics and the triangle inequality to their conditional expectations given the centered primary vector. The [variance example](../../examples/Variance.lean) verifies that all three terms vanish when the threshold is zero.

[PopulationVariance](../../TMO/Variance/PopulationOracle/PopulationVariance.lean) proves `eq: population oracle exact variance decomposition` with the joint event and covariance of indicators on the original data space. [PopulationSupport](../../TMO/Variance/PopulationOracle/PopulationSupport.lean) applies ELU P67–P68 to obtain the two bounds in part (i) of `lem: variance approximation components`. For two null pairs the intersection probability is at most the smaller marginal. Both marginals are the same reference probability, so this gives the identical bound to the Cauchy–Schwarz step. Four vanishing cross entries imply Gaussian block independence. The two support indicators and the four cross indicators are counted separately. The [variance example](../../examples/Variance.lean) specializes the calculation to two screening energies at a spatial null.

### Change in the conditional mean

[ConditionalProducts](../../TMO/Variance/ConditionalMean/ConditionalProducts.lean) uses the two independent regression representations to identify both conditional means as pair averages. [ConditionalMeanTerms](../../TMO/Variance/ConditionalMean/ConditionalMeanTerms.lean) proves `eq: conditional mean exact three term decomposition` almost surely and applies Minkowski's inequality. The probability difference uses the uncentered spatial correlation in its population term.

[ConditionalMeanMoments](../../TMO/Variance/ConditionalMean/ConditionalMeanMoments.lean) proves the bounds on the fourth moment norm of a primary product and all squared-weight perturbation moments. The Gaussian eighth moment is needed even when the two coordinates agree. The bounds in `VarianceRegime` are eventual consequences of `BiasRates` for each index at most one.

[MeanScaleExpansion](../../TMO/Variance/ConditionalMean/MeanScaleExpansion.lean) applies the geometric mean identity at two unit variances. [MeanScaleCancellation](../../TMO/Variance/ConditionalMean/MeanScaleCancellation.lean) cancels the sum of the linear terms pointwise by empirical centering, then controls the supported linear terms and the quadratic remainders on null pairs. This proves part (i) of `lem: conditional mean residualization aggregates`.

[MeanSupportComparison](../../TMO/Variance/ConditionalMean/MeanSupportComparison.lean) verifies the off-diagonal gap by the quadratic form lower bound. The diagonal comparison uses the Berry–Esseen approximations with the actual variance factors. [MeanSupportBound](../../TMO/Variance/ConditionalMean/MeanSupportBound.lean) counts the diagonal separately in each row and proves part (ii).

[MeanNullComparison](../../TMO/Variance/ConditionalMean/MeanNullComparison.lean) uses the common reference law at unit scale and zero correlation. ELU P71 bounds the power series with the shift by four. [MeanNullBound](../../TMO/Variance/ConditionalMean/MeanNullBound.lean) uses the weighted eighth and tenth moments on the complement and gives part (iii). [ConditionalMeanBound](../../TMO/Variance/ConditionalMean/ConditionalMeanBound.lean) sums the three estimates. As in the concluding paragraph of the manuscript proof, the term equal to the target times the square root of the auxiliary dimension is absorbed in the sparsity term. The [variance example](../../examples/Variance.lean) checks separate cancellation of all three conditional mean terms at zero.

### Expected conditional variance and clipping

**Expected conditional variance.** [SelectionCovariance](../../TMO/Variance/ConditionalVariance/SelectionCovariance.lean) defines the joint selection covariance on the distinct rows in two ordered pairs. It realizes both weighted Gram events with the same Gaussian array. This includes ties at the threshold and coincident indices. [ConditionalSelectionCovariance](../../TMO/Variance/ConditionalVariance/ConditionalSelectionCovariance.lean) integrates out the independent residuals for the joint event and the two marginal events. [ConditionalVarianceExpansion](../../TMO/Variance/ConditionalVariance/ConditionalVarianceExpansion.lean) gives the exact split into the centered contribution and the projection change, with the fourth power of the sample size in the denominator.

[CenteredSelectionComparison](../../TMO/Variance/ConditionalVariance/CenteredSelectionComparison.lean) uses the lower quadratic bound on principal blocks of at most four indices. ELU L8 and P74 give the finite Gaussian comparison by whitening, repeating relative eigenvalues over the auxiliary columns and comparing the intersection and two margins. [CenteredContribution](../../TMO/Variance/ConditionalVariance/CenteredContribution.lean) applies the three Wick contractions from ELU P76. The population reference term equals the expected conditional variance of the population estimate, hence is bounded by its variance. This proves part (i) of the weighted product screening covariance bounds. The [example](../../examples/Variance.lean) checks the two contributions separately at zero threshold.

[ClippedCovariance](../../TMO/Variance/ConditionalVariance/Clipping/ClippedCovariance.lean) keeps the boundary of the clipping interval and proves a quadratic lower bound on the interpolation over the distinct rows in the two pairs. The cutoff is the minimum of one sixty-fourth of the model's lower bound and $1/128$. This implements the choice of a sufficiently small constant. [BlockPerturbationMoments](../../TMO/Variance/ConditionalVariance/Clipping/BlockPerturbationMoments.lean) bounds every fixed weighted power of the largest retained increment, with the exponential parameter explicit. [CovarianceClasses](../../TMO/Variance/ConditionalVariance/CovarianceClasses.lean) gives the four signed sums with their original normalization. [ClippingBound](../../TMO/Variance/ConditionalVariance/Clipping/ClippingBound.lean) uses the third power of the raw perturbation on each removed entry and proves the first class bound at every threshold.

### Repeated indices

[PairSymmetries](../../TMO/Variance/ConditionalVariance/RepeatedIndices/PairSymmetries.lean) separates the repeated labels into diagonal, equal or reversed, and three-row configurations. The last sum is four times the sum with the first row shared. [BlockMarginalBound](../../TMO/Variance/ConditionalVariance/RepeatedIndices/BlockMarginalBound.lean) controls either indicator at a spatial null by its one-pair screening probability. [EqualPairContribution](../../TMO/Variance/ConditionalVariance/RepeatedIndices/EqualPairContribution.lean) integrates this bound with the fourth primary product, then counts the nonzero spatial entries separately as in `eq: repeated index equal pair bound`. The [variance example](../../examples/Variance.lean) computes the population covariance for a reversed null pair.

[DiagonalSelection](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalSelection.lean) and [DiagonalChange](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalChange.lean) apply ELU L9–L10 and P84 to the two covariances with a repeated first row. The second group contains one or two distinct rows. The joint law may be singular because the groups can overlap. [ClippedComparison](../../TMO/Variance/ConditionalVariance/Clipping/ClippedComparison.lean) gives the uniform comparison when one of the cross entries is supported.

[DiagonalMass](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalMass.lean), [WeightedBlockSquares](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/WeightedBlockSquares.lean) and [DiagonalTerm](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalTerm.lean) retain the square root of the second marginal and integrate the orders zero and two of the exponential estimate. [DiagonalAggregate](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalAggregate.lean) splits by the second edge and then the cross entries. A squared spectral bound on each row gives the required Frobenius order on summation. [DiagonalRate](../../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalRate.lean) proves `eq: repeated index diagonal pair bound`. The [example](../../examples/Variance.lean) checks the normalized rate for equal dimensions and sparsity one.

[ThreeRowBlock](../../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/ThreeRowBlock.lean) fixes the order of the shared row and the other two rows. At an unsupported triple the population correlation block is the identity. ELU P86 and P87 implement the score expansion of `lem: Gaussian three row`. A fixed eigenbasis along each path reduces likelihood differentiation to independent normal variances. Sign changes of individual rows eliminate the cross terms of the derivative at identity. The proof bounds the second derivative with one marginal envelope, so the manuscript's bound on both marginals suffices.

[TripleLinear](../../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/TripleLinear.lean) proves `eq: repeated index null three row cancellation` before taking expectations. [TripleRemainder](../../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/TripleRemainder.lean) subtracts the two expansions with the same linear coefficients. The cutoff is the logarithm of the inverse target. Its exponential tail is at most the target to the threshold index, which is covered by the marginal envelope. The weighted bound integrates the squared perturbation with the primary product.

[TripleAggregate](../../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/TripleAggregate.lean) uses ELU P88. Subtract the correction on the full sum and bound it separately on the sparse complement. Including repeated labels gives the count $3n^2(s+1)$, which is at most $6n^2s$ by positive sparsity. [ConditionalVarianceRate](../../TMO/Variance/ConditionalVariance/ConditionalVarianceRate.lean) absorbs the logarithm squared using the exponential series. [TripleRate](../../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/TripleRate.lean) proves `eq: repeated index three row bound`, retaining all four pair orderings. [RepeatedContribution](../../TMO/Variance/ConditionalVariance/RepeatedIndices/RepeatedContribution.lean) combines the three cases in `Model.classTwo_bound`. The [example](../../examples/Variance.lean) expands the normalized bound at threshold index one.

### Four distinct rows with support

[FourRowBlock](../../TMO/Variance/ConditionalVariance/SupportedPairs/FourRowBlock.lean) orders the rows by the two pairs. The selection covariance is exactly the covariance of the two weighted Gram indicators on this block. Distinctness gives an injective restriction and transfers the lower eigenvalue bound. [FourRowBounds](../../TMO/Variance/ConditionalVariance/SupportedPairs/FourRowBounds.lean) checks both cross blocks at the clipped margins, including a small enlargement used in the Gaussian coefficient estimates.

[FourRowChange](../../TMO/Variance/ConditionalVariance/SupportedPairs/FourRowChange.lean) separates the two changes in `eq: feasible class third contribution integral`. The proof compares the margins at the centered cross block and then compares the cross blocks at the clipped margins. For the latter estimate ELU P89–P90 telescope the Gaussian tensor powers. For the former ELU P91–P95 apply the Gaussian likelihood estimates to an independent component of each margin, so that the even-function covariance comparison uses fixed coordinates. The resulting finite changes suffice for `eq: feasible class third contribution pointwise bound`.

[FourRowMoments](../../TMO/Variance/ConditionalVariance/SupportedPairs/FourRowMoments.lean) integrates the absolute residual product times these bounds. The centered cross block in the margin estimate makes the cubic term unnecessary. The [example](../../examples/Variance.lean) gives the quadratic bound when this block is zero.

[SupportedCrossWeight](../../TMO/Variance/ConditionalVariance/SupportedPairs/SupportedCrossWeight.lean) bounds the four coefficients by the centered absolute and squared row sums. [SupportedCrossRate](../../TMO/Variance/ConditionalVariance/SupportedPairs/SupportedCrossRate.lean) applies ELU P96 to the supported pairs, a subset of the excluded completions counted for the fourth class. This proves `eq: feasible covariance third aggregate` in `Model.classThree_bound` for every threshold, with bound proportional to $V^2s\sqrt d/n$.

### Four distinct rows at null pairs

[NullPairGeometry](../../TMO/Variance/ConditionalVariance/NullPairs/NullPairGeometry.lean) and [NullFourBlock](../../TMO/Variance/ConditionalVariance/NullPairs/NullFourBlock.lean) check the common domain and selection probability bound for disjoint null pairs. [NullEndpoint](../../TMO/Variance/ConditionalVariance/NullPairs/NullEndpoint.lean) proves `eq: feasible class exact endpoint decomposition` with the diagonal linear term subtracted from both sides. [NullInteraction](../../TMO/Variance/ConditionalVariance/NullPairs/NullInteraction.lean) implements the interaction and single cross-entry bounds using ELU P90. The twelve ordered products use distinct cross positions.

[FourLinear](../../TMO/Variance/ConditionalVariance/NullPairs/FourLinear.lean) sums the diagonal terms in `eq: feasible class marginal linear components` over unrestricted row labels. Each term leaves at least one free row and vanishes on summing by empirical centering. [FourLinearBound](../../TMO/Variance/ConditionalVariance/NullPairs/FourLinearBound.lean) and [FourLinearRate](../../TMO/Variance/ConditionalVariance/NullPairs/FourLinearRate.lean) use the same zero convention for coincident cross labels. ELU P96 counts the excluded completions and gives the sparsity term.

[NullMarginRemainder](../../TMO/Variance/ConditionalVariance/NullPairs/NullMarginRemainder.lean) uses ELU P95 to expand each endpoint at the identity with the centered cross entry fixed. Subtraction gives the same linear component as the manuscript's double integral. The intermediate quadratic bound uses $V^2+\Delta_T^2$ in place of $(V+\Delta_T)\Delta_T$. [NullInteractionMoments](../../TMO/Variance/ConditionalVariance/NullPairs/NullInteractionMoments.lean) and [NullEndpointMoments](../../TMO/Variance/ConditionalVariance/NullPairs/NullEndpointMoments.lean) integrate the orders zero, one and two with the fourth primary product. This gives the same aggregate rate in `eq: feasible class marginal remainder aggregate`.

[NullWeightSums](../../TMO/Variance/ConditionalVariance/NullPairs/NullWeightSums.lean) applies ELU P97 and the squared row bounds. [NullCrossRate](../../TMO/Variance/ConditionalVariance/NullPairs/NullCrossRate.lean) proves `Model.classFour_bound` with the three terms of the fourth class. The [examples](../../examples/Variance.lean) check the marginal remainder at a zero cross entry and the restricted linear term at equal dimensions and sparsity one.

[ConditionalVarianceBound](../../TMO/Variance/ConditionalVariance/ConditionalVarianceBound.lean) combines the four classes and adds the centered contribution. Its `Model.meanCondVar_bound` is part (iii) of `lem: variance approximation components`. All constants are functions of the original model bounds.

### Normalization and the supremum

[VarianceNormalization](../../TMO/Variance/VarianceNormalization.lean) divides the two standard deviations by the positive target, compares the conditional mean error to the four terms of `eq: mathcal V` and proves the three estimates in the final part of the proof of Lemma 4.3. The two smallness bounds used to compare rates follow separately from `BiasRates.rate`.

[StandardDeviationBound](../../TMO/StandardDeviationBound.lean#L70) proves `TMO.standard_deviation_bound` for a fixed positive index at most one. It uses the variance reduction, the three bounds and the nonempty ray from Lemma 4.1. The constant is chosen before the law array, growth filter and threshold.

## Relation to the manuscript

For four distinct rows, finite changes of tensor powers bound the cross terms. Expanding both endpoints at the identity gives the same linear term as the manuscript. The weighted moment bound absorbs the quadratic error.

## Reusable ELU inputs

[Isserlis’ formula](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/L5-isserlis.md) · [Gaussian total variation in relative coordinates](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/L8-gaussian-tv.md) · [Finite Gaussian chaos transfer](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/L9-janson.md) · [Even Gaussian covariance contraction](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/L10-veraar.md) · [A conditional standard deviation comparison](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P66-variance-components.md) · [Gaussian array comparison](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P74-gaussian-array-comparison.md) · [Changes and interactions of Gaussian tensor transfers](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P89-tensor-difference.md)

## Checked examples

[Independent](../../examples/Independent.lean) · [Variance](../../examples/Variance.lean)
