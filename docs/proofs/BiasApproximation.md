# Lemma 4.2 · Bias Approximation

[`TMO.bias_approximation`](../../TMO/BiasApproximation.lean#L42) · [Model](../MODEL.md) · [All results](../RESULTS.md) · [Dependencies](../DEPENDENCIES.md)

Manuscript label `lem: bias decomposition`

## Statement and assumptions

Fix $0\le\eta\le1$ and suppose `BiasRates` holds. Over the whole selected set, the absolute difference of signed bias and $B_{n,d}(\delta)$, divided by $V_n$, is eventually at most a common constant times

$$
dV_n^{1+\eta}\log(V_n^{-1})+\frac{1}{\sqrt d}+\frac{s\sqrt d}{n}.
$$

The proof separates the normal approximation to the oracle from the change in selection caused by feasible residualization. The constant can depend on the model bounds and the fixed index. It precedes the choice of array and thresholds.

## Proof

[Oracle screening](../../TMO/Shared/GaussianRepresentation/OracleScreen.lean) fixes the statistic used on both oracle arrays. The [block comparison](../../TMO/Shared/Covariance/BlockScale.lean) also enters Theorem 5.2.

### Signed decomposition

[ExactBias](../../TMO/Bias/Decomposition/ExactBias.lean) follows `lem: exact bias decomposition`. The oracle uses the centered auxiliaries and population regression coefficients. The feasible and oracle events both use the weak absolute threshold. Their signed indicator difference is integrated against the primary product under the same data law. The independent comparison term follows from Gaussian regression and ELU's product moment formula.

[BiasAggregation](../../TMO/Bias/Decomposition/BiasAggregation.lean) follows `eq: bias decomposition apply 1` and `eq: screening decomposition`. The centered weight rows sum to zero, permitting subtraction of the same Gaussian null probability. The first remaining term uses at most one diagonal entry plus the off-diagonal sparsity budget. The second term uses the absolute row sum of the centered covariance.

[BiasRates](../../TMO/Model/BiasRates.lean) keeps the single limit of `eq: bias approximation conditions` and derives the local condition and the two cases of `eq: bias logarithmic square absorption`. [BiasComponents](../../TMO/Bias/Decomposition/BiasComponents.lean) and [BiasReduction](../../TMO/Bias/Decomposition/BiasReduction.lean) prove the relative bound uniformly over the actual threshold set, given both parts of `lem: decomposition approximation`. The two inputs are `Model.OracleApproximation` for every pair and nonnegative threshold, and `Model.FeasibleCorrection` for the signed aggregate on the selected set. The [zero-threshold example](../../examples/Bias.lean) evaluates both biases and the correction exactly. The [independent array](../../examples/Independent.lean) meets the rate condition at index one.

### Gaussian comparison for the oracle

[OracleRotation](../../TMO/Shared/GaussianRepresentation/OracleRotation.lean) proves the first term of `eq: part i break` using `Model.oracle_regression` and the same orthogonal rotation as in the conditional argument. The matrix identity yields all pairs on one space. ELU P45 applies the Berry–Esseen theorem to centered weighted products with third moments bounded by the Wick and Cauchy–Schwarz calculation. Taking left limits handles the two weak screening inequalities with no restriction on atoms.

[OracleScales](../../TMO/Shared/Covariance/OracleScales.lean) and [OracleParameters](../../TMO/Shared/Covariance/OracleParameters.lean) give the trace bound in `eq: oracle normal mean comparison` and the two variance factors of `eq: oracle normal variance comparison`. The auxiliary ratio uses the squared Frobenius norm before regression in its denominator. The spatial ratio uses the uncentered unit correlations in its denominator. [OracleComparison](../../TMO/Bias/Oracle/OracleComparison.lean) applies the mean value theorem to the logarithm of the scale, then uses the location and log-scale comparison in ELU P44.

[OracleApproximation](../../TMO/Bias/Oracle/OracleApproximation.lean) proves part (i) of `lem: decomposition approximation`. `Bounds.oracle_approximation` chooses a common constant before dimensions, law, pair and threshold. The small-centering condition holds eventually on every growing array. The [independent example](../../examples/Independent.lean) gives a common error bound proportional to the reciprocal square root of the sample size. `BiasRates.bias_of_correction` reduces the remaining proof to the signed estimate `Model.FeasibleCorrection` proved below.

### Projection moments and the two laws

[ProjectionMoments](../../TMO/Shared/Projection/ProjectionMoments.lean) and [WeightedProjection](../../TMO/Shared/Projection/WeightedProjection.lean) prove `lem: projection residualization bounds` and the moment estimates in the proof of the rare null bound. The centered vector is Gaussian with covariance supported on the range of the centering projection. ELU L6 supplies the exact moment product in `eq: projection gaussian direction product` in dimension $n-1$. ELU P50–P52 apply the lower quadratic bound, the cubic diagonal estimate and the expansion into three terms. The resulting coefficient $24 C^3/c$ multiplies $mV$ at order $2m$. This uses the diagonal bound $C^2$ from the operator and target bounds to cover all sample sizes.

The Gaussian fourth moment, Hölder’s inequality and Cauchy–Schwarz control the primary product weight without independence. `Model.projection_low_moments` gives both remaining displays. `Model.R` takes the maximum over the two diagonal changes and the off-diagonal change. `Model.weighted_R` and `Model.weighted_zero` give the weighted moments needed to sum the exponential series. The [independent example](../../examples/Independent.lean) exhibits the bound $24m/n$ at every order.

[ScreeningLaw](../../TMO/Shared/Screening/ScreeningLaw.lean) uses the same residual eigenvalues for the two probabilities in `eq: feasible conditional screening representations`. ELU P53 treats every pair, including singular pairs. ELU P54 conditions with respect to the primary vector while retaining its product as the weight. `Model.S_eq_change_H` then identifies the original signed correction with the expectation of the product times the change in the screening probability.

[FeasibleDecomposition](../../TMO/Bias/Residualization/FeasibleDecomposition.lean) gives the three terms of `eq: feasible residualization exact aggregate decomposition`. The zero entries of the original spatial correlation matrix define the nulls. The scale coefficient is the real derivative of the screening probability in scale at unit scale and zero correlation. The identity is algebraic in this coefficient. The derivative bound is proved in the screening perturbation step below.

[ConditionalSelection](../../TMO/Shared/Screening/ConditionalSelection.lean) states the first conditional probability itself, as an almost sure equality of conditional expectations for the sigma-algebra generated by the entire centered primary vector. The [bias example](../../examples/Bias.lean) checks zero-threshold selection and combines both exact decompositions.

### Linear cancellation and sparse pairs

[ScaleRemainder](../../TMO/Bias/Residualization/ScaleRemainder.lean) uses the exact quadratic remainder in square root coordinates for `eq: feasible scale perturbation bound`. ELU P55 allows zero projected diagonal entries. The first two weighted moments of the maximum of the three changes bound the weighted expectation by a constant times the squared target variance.

[ScaleCancellation](../../TMO/Bias/Residualization/ScaleCancellation.lean) proves `eq: centering cancellation` on each realization. ELU P56 transfers the resulting zero sum to the sparse complement. `Model.nullScale_bound` then gives the signed aggregate bound before the scale derivative is applied. `Model.nullScale_term` takes the uniform derivative bound as an explicit input.

[ScreeningPerturbation](../../TMO/Bias/Residualization/ScreeningPerturbation.lean) closes the derivative input in the scale contribution. ELU P57–P61 implement the likelihood argument of `lem: screening derivative bounds`. A fixed orthogonal rotation maps each Gaussian product to half the difference of squares. The covariance eigenvalues are the scale plus and minus the covariance. The double tail event is fixed. Differentiating the likelihood integrates the score and the squared score plus its derivative on this event. Swapping the rotated coordinates cancels the first-order change in covariance at independence. The scale derivative remains.

[WeakSelection](../../TMO/Bias/Residualization/WeakSelection.lean) takes the weak cutoff in `eq: feasible weak strong pairs` equal to one eighth. Both rotated variances have a fixed lower bound when the maximum entry change is at most one eighth. The mean value bound then applies. On the complement the absolute probability change is bounded by one, which is at most eight times the maximum entry change.

### Null pairs and the uniform bound

[NullScreening](../../TMO/Bias/RarePairs/NullScreening.lean) obtains `eq: rare feasible probability envelope` from conditional expectation and the exact threshold definition. It bounds both distances from the independent reference and the second moment used in `eq: rare screening good event probability`. [NullOutside](../../TMO/Bias/RarePairs/NullOutside.lean) bounds the remainder outside this event's fixed-radius counterpart by a constant plus a linear function of the entry change.

[GaussianGramReference](../../TMO/Bias/RarePairs/GaussianGramReference.lean) combines the comparison on a high-probability event in ELU P65 with the tail bounds of P61. The transport argument applies the derivative inequalities to the logarithm of the probability plus the exponential of the negative log level. At level $\log(1/V_n)$ the added term equals $V_n$, bounded by $V_n^\eta$ for the range of Lemma 4.2. This combines the positive and zero probability cases and retains the logarithmic factors in the statement.

[CorrectionRegime](../../TMO/Bias/Residualization/CorrectionRegime.lean) derives the finite size conditions on centering and the exponential series from the single rate hypothesis. [StrongSelection](../../TMO/Bias/Residualization/StrongSelection.lean) uses the two Berry–Esseen comparisons of `eq: feasible strong gaussian decomposition` including the diagonal. [SparseSelection](../../TMO/Bias/Residualization/SparseSelection.lean) uses sparsity on the weak pairs and the absolute row bound on pairs exceeding one eighth.

[RareReference](../../TMO/Bias/RarePairs/RareReference.lean) gives parts (i) and (ii) of `lem: rare null pair screening`. On the good event the projected and reference laws have comparable probabilities after adding the target variance to each. This makes the logarithmic comparison valid also for events of probability zero. The added term is at most the target variance raised to the index. A common Taylor expansion for the two laws then leaves a quadratic remainder.

[NullMoments](../../TMO/Bias/RarePairs/NullMoments.lean) proves the weighted exponential bound of part (iii) by summing the moment estimates at all orders. [NullAggregate](../../TMO/Bias/RarePairs/NullAggregate.lean) combines the local estimate and the third-moment bound outside the neighborhood. [FeasibleCorrection](../../TMO/Bias/Residualization/FeasibleCorrection.lean) adds these bounds to the scale and sparse contributions. This supplies part (ii) of `lem: decomposition approximation`.

[BiasApproximation](../../TMO/BiasApproximation.lean#L42) proves `TMO.bias_approximation`. For each fixed index in the closed unit interval and fixed model bounds, one constant works across arrays of laws. The eventual inequality bounds the supremum in `eq: bias approximation` with all three terms. The [independent example](../../examples/Independent.lean) specializes the rate to $\log(n)/n+2/\sqrt n$ at index one when the two dimensions agree and the sparsity budget is one.

## Relation to the manuscript

The local likelihood argument adds the target variance before taking logarithms. This covers zero probabilities with the same bound for every admissible index.

## Reusable ELU inputs

[L4 · Berry–Esseen for independent real summands](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/L4-berry-esseen.md) · [L5 · Isserlis’ formula](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/L5-isserlis.md) · [L6 · Muirhead direction moments](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/L6-muirhead-direction.md) · [P45 · Normal approximation for weighted Gram entries](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P45-gaussian-gram-approximation.md) · [P57 · Likelihoods for Gaussian variance changes](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P57-gaussian-variance-sample.md) · [P60 · Transport of Gaussian event probabilities](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P60-variance-transport.md) · [P61 · Perturbation of a two-sided Gaussian Gram tail](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P61-gaussian-gram-perturbation.md) · [P65 · Comparison on an event of large probability](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P65-gaussian-gram-reference.md)

## Checked examples

[Independent](../../examples/Independent.lean) · [Bias](../../examples/Bias.lean) · [RareReference](../../examples/RareReference.lean)
