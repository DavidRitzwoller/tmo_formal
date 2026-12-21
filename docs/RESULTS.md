# Statements and assumptions

The target is the variance of the empirical mean of outcome zero. Sections 3 and 4 give the intercept-only model, proportional covariance, sparsity and balance, unit diagonals, uniform conditioning and joint Gaussianity. The simplified estimator uses unnormalized centered residuals, regresses each centered auxiliary outcome on the centered primary outcome, and thresholds the absolute empirical covariance for every ordered pair including the diagonal.

The [registry](../registry/results.json) distinguishes open statements from proved theorems. A conditional implication has no standing as a completed result.

| Result | Quantifiers and dependencies |
|---|---|
| Lemma 4.1 | Nonempty closed ray for every nonnegative index, at least three units and at least two auxiliaries. Endpoint equivalent for each fixed positive index under the three endpoint rate conditions. |
| Lemma 4.2 | Uniform signed bias error over the selected thresholds, including index zero. |
| Lemma 4.3 | Uniform relative standard deviation for each fixed index in (0,1]. |
| Theorem 4.1 | Uniform relative root mean squared error approximation under the conditions of Lemma 4.3. |
| Theorem 4.2 | Infimum over all measurable estimators and supremum over the model class. Part (ii) uses law-specific endpoints. Both logarithmic losses must be retained. |
| Theorem 5.1 | Fixed grid of true endpoints, largest index in ties, tail balance of signed covariances, and both regret bounds at the bias oracle rate. |
| Theorem 5.2 | Empirical quartiles of all ordered covariance entries and a pilot comparable to the target with probability tending to one. The conclusion is relative convergence in probability. |

## Formal dependencies

- [Estimator](../TMO/Estimator.lean) implements the simplified estimator in the displays labeled `eq: baseline auxiliary covariance statistic`, `eq: baseline auxiliary covariance residuals` and `eq: V hat`. The [boundary example](../examples/Estimator.lean) retains an exact tie and then removes the last diagonal entry.
- [Model](../TMO/Model.lean) uses the law of the data. The outcome-specific common means can be arbitrary. The bounds on the two quadratic forms and on absolute row sums use fixed constants across laws. The variance expression in `eq: objective` agrees with the actual variance by [Model.variance_mean](../TMO/Moments.lean). This module also proves square integrability of each screened estimator. The [independent Gaussian example](../examples/Independent.lean) constructs the model and evaluates the variance for all sample sizes of at least three.
- [Risk](../TMO/Risk.lean) follows `eq: risk decomposition` and `eq: risk approximation reduction`. The formal inequality holds separately for every threshold in the specified set with a common constant. The finite assembly `Model.risk_of_bias_sd` still requires the estimates of Lemmas 4.2 and 4.3.
- [Thresholds](../TMO/Thresholds.lean) proves that every row has a null partner. The constraints are exactly those of the finite maximum, since the maximum is at most a level if and only if every entry is at most that level.

### Lemma 4.1(i)

[Oracle](../TMO/Oracle.lean) follows `eq: exact screening oracle covariance`. The auxiliary residual array is independent of the centered primary column. On the event of positive centered sum of squares, ELU's `centered_loss_min_iff` identifies the unique slope and `residualize_eq_project_sub` identifies the feasible residual with the projected oracle residual.

[Projection](../TMO/Projection.lean) verifies the Schur complement bounds, `eq: continuity positive projected diagonal` and `eq: exact feasible screening joint representation`. If a projection row vanishes then every two observations outside that row coincide. The positive definite covariance makes each such contrast a nondegenerate Gaussian, which excludes this event almost surely. Conditioning is implemented using the marginal law of the independent oracle array at each fixed primary residual vector.

[ScreeningContinuity](../TMO/ScreeningContinuity.lean) proves `lem: feasible screening continuity` for every ordered pair. The proof tests a single rotated Gaussian product for atoms. ELU handles zero residual variance as the square of a Gaussian, and positive residual variance by conditioning on the first factor. The remaining products are independent. The final step integrates the conditional assertion over the primary vector and applies continuity of the absolute tails.

`Model.reparametrization_ray` proves the nonempty closed ray with the actual infimum as left endpoint, including index zero. The [independent example](../examples/Independent.lean) applies it at three units and two auxiliaries.

### Lemma 4.1(ii)

[Asymptotics](../TMO/Asymptotics.lean) defines an array of admissible laws with common bounds and separately varying dimensions. The three limits in `EndpointRates` retain both logarithmic factors. The [independent example](../examples/Independent.lean) verifies them for an array with as many auxiliaries as units.

`Growth.endpoint_of_moderate` applies the lower and upper comparisons in the proof of `lem: selected set characterization` to the actual ray of part (i). The intermediate conclusion `ModelArray.NullModerate` requires the logarithmic probability estimate uniformly over all null pairs for each fixed positive threshold multiplier.

[AuxiliaryScales](../TMO/AuxiliaryScales.lean) follows `lem: auxiliary outcome covariance bounds`. The eigenvalues of the residual covariance determine the rotated weights. The reference variance uses the uncorrected block. The trace identity, the rank-one expansion of the squared Frobenius norm and the lower bound on the uncorrected block give `Model.auxRatio_error` with the explicit inverse-dimension factor. The independent example checks unit relative scale and zero trace loss.

[ConditionalScreening](../TMO/ConditionalScreening.lean) implements `eq: exact screening pair parameters` and `eq: null moderate deviation standardization`. At fixed primary vectors, the conditional shift and scale are expressed in terms of the rotated weights. `ScreeningRows.moderate` proves both signed tail limits after standardization, allowing arbitrary varying ordered pairs and vectors satisfying `GoodPrimary` eventually.

[ProjectionEvent](../TMO/ProjectionEvent.lean) intersects the event labeled `eq: null moderate deviation projection event` with the probability-one conditions from part (i). On that event the pair scale tends to one and the correlation tends to zero. [ConditionalRate](../TMO/ConditionalRate.lean) uses the two high-level rates separately to control the standardized shift and the size of the two adjusted levels. The sign of the conditional shift is retained when taking the upper and lower tails.

[UnconditionalRate](../TMO/UnconditionalRate.lean) uses the exceptional power equal to one plus the target exponent. It applies the conditional probability sandwich on the disjoint union of primary-vector events and then on the disjoint union of null pairs. The resulting `EndpointRates.endpoint_of_stability` uses [ModelArray.ProjectionStability](../TMO/ProjectionStability.lean). This hypothesis records the uniform little-o estimate with each fixed positive power and one constant across pairs.

[CenteredBounds](../TMO/CenteredBounds.lean) and [PrimaryTails](../TMO/PrimaryTails.lean) bound the centered covariance entries and the variances of the two primary coordinates and their covariance images. [PrimaryEvent](../TMO/PrimaryEvent.lean) combines the four tails with a lower bound on the primary squared norm. [PrimaryPerturbation](../TMO/PrimaryPerturbation.lean) bounds the exact projection change on this event. [NullProjection](../TMO/NullProjection.lean) proves the required probability bound, with one constant per power for all null pairs.

[Reparametrization](../TMO/Reparametrization.lean#L38) combines the ray and the endpoint into `TMO.reparametrization`. The first conjunct is a finite statement for every admissible law. The second quantifies over arrays of laws, filters and fixed positive indices. The endpoint scale uses twice the index times the auxiliary block squared Frobenius norm divided by the squared auxiliary dimension, times the log inverse variance, all under the square root. Its eventual positivity justifies the ratio formulation. The [independent example](../examples/Independent.lean) applies both conjuncts to Gaussian data, including the case of an arbitrary fixed positive index in the limit.

### Lemma 4.2

[ExactBias](../TMO/ExactBias.lean) follows `lem: exact bias decomposition`. The oracle uses the centered auxiliaries and population regression coefficients. The feasible and oracle events both use the weak absolute threshold. Their signed indicator difference is integrated against the primary product under the same data law. The independent comparison term follows from Gaussian regression and ELU's product moment formula.

[BiasAggregation](../TMO/BiasAggregation.lean) follows `eq: bias decomposition apply 1` and `eq: screening decomposition`. The centered weight rows sum to zero, permitting subtraction of the same Gaussian null probability. The first remaining term uses at most one diagonal entry plus the off-diagonal sparsity budget. The second term uses the absolute row sum of the centered covariance.

[BiasRates](../TMO/BiasRates.lean) keeps the single limit of `eq: bias approximation conditions` and derives the local condition and the two cases of `eq: bias logarithmic square absorption`. [BiasComponents](../TMO/BiasComponents.lean) and [BiasReduction](../TMO/BiasReduction.lean) prove the relative bound uniformly over the actual threshold set, given both parts of `lem: decomposition approximation`. The two inputs are `Model.OracleApproximation` for every pair and nonnegative threshold, and `Model.FeasibleCorrection` for the signed aggregate on the selected set. The [zero-threshold example](../examples/Bias.lean) evaluates both biases and the correction exactly. The [independent array](../examples/Independent.lean) meets the rate condition at index one.

[OracleRotation](../TMO/OracleRotation.lean) proves the first term of `eq: part i break` using `Model.oracle_regression` and the same orthogonal rotation as in the conditional argument. The matrix identity yields all pairs on one space. ELU P45 applies the Berry–Esseen theorem to centered weighted products with third moments bounded by the Wick and Cauchy–Schwarz calculation. Taking left limits handles the two weak screening inequalities with no restriction on atoms.

[OracleScales](../TMO/OracleScales.lean) and [OracleParameters](../TMO/OracleParameters.lean) give the trace bound in `eq: oracle normal mean comparison` and the two variance factors of `eq: oracle normal variance comparison`. The auxiliary ratio uses the squared Frobenius norm before regression in its denominator. The spatial ratio uses the uncentered unit correlations in its denominator. [OracleComparison](../TMO/OracleComparison.lean) applies the mean value theorem to the logarithm of the scale, then uses the location and log-scale comparison in ELU P44.

[OracleApproximation](../TMO/OracleApproximation.lean) proves part (i) of `lem: decomposition approximation`. `Bounds.oracle_approximation` chooses a common constant before dimensions, law, pair and threshold. The small-centering condition holds eventually on every growing array. The [independent example](../examples/Independent.lean) gives a common error bound proportional to the reciprocal square root of the sample size. `BiasRates.bias_of_correction` reduces the remaining proof to the signed estimate `Model.FeasibleCorrection` proved below.

[ProjectionMoments](../TMO/ProjectionMoments.lean) and [WeightedProjection](../TMO/WeightedProjection.lean) prove `lem: projection residualization bounds` and the moment estimates in the proof of the rare null bound. The centered vector is Gaussian with covariance supported on the range of the centering projection. ELU L6 supplies the exact moment product in `eq: projection gaussian direction product` in dimension $n-1$. ELU P50–P52 apply the lower quadratic bound, the cubic diagonal estimate and the expansion into three terms. The resulting coefficient $24 C^3/c$ multiplies $mV$ at order $2m$. This uses the diagonal bound $C^2$ from the operator and target bounds to cover all sample sizes.

The Gaussian fourth moment, Hölder’s inequality and Cauchy–Schwarz control the primary product weight without independence. `Model.projection_low_moments` gives both remaining displays. `Model.R` takes the maximum over the two diagonal changes and the off-diagonal change. `Model.weighted_R` and `Model.weighted_zero` give the weighted moments needed to sum the exponential series. The [independent example](../examples/Independent.lean) exhibits the bound $24m/n$ at every order.

[ScreeningLaw](../TMO/ScreeningLaw.lean) uses the same residual eigenvalues for the two probabilities in `eq: feasible conditional screening representations`. ELU P53 treats every pair, including singular pairs. ELU P54 conditions with respect to the primary vector while retaining its product as the weight. `Model.S_eq_change_H` then identifies the original signed correction with the expectation of the product times the change in the screening probability.

[FeasibleDecomposition](../TMO/FeasibleDecomposition.lean) gives the three terms of `eq: feasible residualization exact aggregate decomposition`. The zero entries of the original spatial correlation matrix define the nulls. The scale coefficient is the real derivative of the screening probability in scale at unit scale and zero correlation. The identity is algebraic in this coefficient. The derivative bound is proved in the screening perturbation step below.

[ConditionalSelection](../TMO/ConditionalSelection.lean) states the first conditional probability itself, as an almost sure equality of conditional expectations for the sigma-algebra generated by the entire centered primary vector. The [bias example](../examples/Bias.lean) checks zero-threshold selection and combines both exact decompositions.

[ScaleRemainder](../TMO/ScaleRemainder.lean) uses the exact quadratic remainder in square root coordinates for `eq: feasible scale perturbation bound`. ELU P55 allows zero projected diagonal entries. The first two weighted moments of the maximum of the three changes bound the weighted expectation by a constant times the squared target variance.

[ScaleCancellation](../TMO/ScaleCancellation.lean) proves `eq: centering cancellation` on each realization. ELU P56 transfers the resulting zero sum to the sparse complement. `Model.nullScale_bound` then gives the signed aggregate bound before the scale derivative is applied. `Model.nullScale_term` takes the uniform derivative bound as an explicit input.

[ScreeningPerturbation](../TMO/ScreeningPerturbation.lean) closes the derivative input in the scale contribution. ELU P57–P61 implement the likelihood argument of `lem: screening derivative bounds`. A fixed orthogonal rotation maps each Gaussian product to half the difference of squares. The covariance eigenvalues are the scale plus and minus the covariance. The double tail event is fixed. Differentiating the likelihood integrates the score and the squared score plus its derivative on this event. Swapping the rotated coordinates cancels the first-order change in covariance at independence. The scale derivative remains.

[WeakSelection](../TMO/WeakSelection.lean) takes the weak cutoff in `eq: feasible weak strong pairs` equal to one eighth. Both rotated variances have a fixed lower bound when the maximum entry change is at most one eighth. The mean value bound then applies. On the complement the absolute probability change is bounded by one, which is at most eight times the maximum entry change.

[NullScreening](../TMO/NullScreening.lean) obtains `eq: rare feasible probability envelope` from conditional expectation and the exact threshold definition. It bounds both distances from the independent reference and the second moment used in `eq: rare screening good event probability`. [NullOutside](../TMO/NullOutside.lean) bounds the remainder outside this event's fixed-radius counterpart by a constant plus a linear function of the entry change.

The ELU transport argument applies the derivative inequalities to the logarithm of the probability plus the exponential of the negative log level. At level $\log(1/V_n)$ the added term equals $V_n$, bounded by $V_n^\eta$ for the range of Lemma 4.2. This combines the positive and zero probability cases and retains the logarithmic factors in the statement.

[CorrectionRegime](../TMO/CorrectionRegime.lean) derives the finite size conditions on centering and the exponential series from the single rate hypothesis. [StrongSelection](../TMO/StrongSelection.lean) uses the two Berry–Esseen comparisons of `eq: feasible strong gaussian decomposition` including the diagonal. [SparseSelection](../TMO/SparseSelection.lean) uses sparsity on the weak pairs and the absolute row bound on pairs exceeding one eighth.

[RareReference](../TMO/RareReference.lean) gives parts (i) and (ii) of `lem: rare null pair screening`. On the good event the projected and reference laws have comparable probabilities after adding the target variance to each. This makes the logarithmic comparison valid also for events of probability zero. The added term is at most the target variance raised to the index. A common Taylor expansion for the two laws then leaves a quadratic remainder.

[NullMoments](../TMO/NullMoments.lean) proves the weighted exponential bound of part (iii) by summing the moment estimates at all orders. [NullAggregate](../TMO/NullAggregate.lean) combines the local estimate and the third-moment bound outside the neighborhood. [FeasibleCorrection](../TMO/FeasibleCorrection.lean) adds these bounds to the scale and sparse contributions. This supplies part (ii) of `lem: decomposition approximation`.

[BiasApproximation](../TMO/BiasApproximation.lean#L42) proves `TMO.bias_approximation`. For each fixed index in the closed unit interval and fixed model bounds, one constant works across arrays of laws. The eventual inequality bounds the supremum in `eq: bias approximation` with all three terms. The [independent example](../examples/Independent.lean) specializes the rate to $\log(n)/n+2/\sqrt n$ at index one when the two dimensions agree and the sparsity budget is one.

### Lemma 4.3

[PopulationOracle](../TMO/PopulationOracle.lean) uses population means and slopes for the auxiliary array. The primary products retain empirical centering. [PopulationScreening](../TMO/PopulationScreening.lean) obtains the screening probability under the original spatial matrix. [VarianceReduction](../TMO/VarianceReduction.lean) follows `eq: variance component reduction` by applying total variance to both statistics and the triangle inequality to their conditional expectations given the centered primary vector. The [variance example](../examples/Variance.lean) verifies that all three terms vanish when the threshold is zero.
