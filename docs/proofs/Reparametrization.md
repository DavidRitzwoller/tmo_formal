# Lemma 4.1 · Reparametrization

[`TMO.reparametrization`](../../TMO/Reparametrization.lean#L38) · [Model](../MODEL.md) · [All results](../RESULTS.md) · [Dependencies](../DEPENDENCIES.md)

Manuscript label `lem: selected set characterization`

## Statement and assumptions

For $n\ge3$, $d\ge2$ and $\eta\ge0$, the feasible thresholds form the nonempty closed ray starting at their infimum. For every fixed $\eta>0$ under `EndpointRates`, the left endpoint divided by $\sqrt{2\eta v_0^{(d)}\log(V_n^{-1})}$ tends to one. Part (ii) allows indices above one.

The proof first excludes atoms by conditioning on the primary residuals. A uniform moderate-deviation estimate for null pairs then places the endpoint between two fixed multiples of its asymptotic scale.

## Proof

The [bracketing lemma](../../TMO/Reparametrization/ModerateDeviations/Inversion.lean) turns the probability calculation into the endpoint statement.

### Continuity and the closed ray

[Oracle](../../TMO/Shared/GaussianRepresentation/Oracle.lean) follows `eq: exact screening oracle covariance`. The auxiliary residual array is independent of the centered primary column. On the event of positive centered sum of squares, ELU's `centered_loss_min_iff` identifies the unique slope and `residualize_eq_project_sub` identifies the feasible residual with the projected oracle residual.

[Projection](../../TMO/Shared/Projection/Projection.lean) verifies the Schur complement bounds, `eq: continuity positive projected diagonal` and `eq: exact feasible screening joint representation`. If a projection row vanishes then every two observations outside that row coincide. The positive definite covariance makes each such contrast a nondegenerate Gaussian, which excludes this event almost surely. Conditioning is implemented using the marginal law of the independent oracle array at each fixed primary residual vector.

[ScreeningContinuity](../../TMO/Reparametrization/ScreeningContinuity.lean) proves `lem: feasible screening continuity` for every ordered pair. The proof tests a single rotated Gaussian product for atoms. ELU handles zero residual variance as the square of a Gaussian, and positive residual variance by conditioning on the first factor. The remaining products are independent. The final step integrates the conditional assertion over the primary vector and applies continuity of the absolute tails.

`Model.reparametrization_ray` proves the nonempty closed ray with the actual infimum as left endpoint, including index zero. The [independent example](../../examples/Independent.lean) applies it at three units and two auxiliaries.

### Tail inversion and the reference scale

[Asymptotics](../../TMO/Model/Asymptotics.lean) defines an array of admissible laws with common bounds and separately varying dimensions. The three limits in `EndpointRates` retain both logarithmic factors. The [independent example](../../examples/Independent.lean) verifies them for an array with as many auxiliaries as units.

`Growth.endpoint_of_moderate` applies the lower and upper comparisons in the proof of `lem: selected set characterization` to the actual ray of part (i). The intermediate conclusion `ModelArray.NullModerate` requires the logarithmic probability estimate uniformly over all null pairs for each fixed positive threshold multiplier.

[AuxiliaryScales](../../TMO/Shared/Covariance/AuxiliaryScales.lean) follows `lem: auxiliary outcome covariance bounds`. The eigenvalues of the residual covariance determine the rotated weights. The reference variance uses the uncorrected block. The trace identity, the rank-one expansion of the squared Frobenius norm and the lower bound on the uncorrected block give `Model.auxRatio_error` with the explicit inverse-dimension factor. The independent example checks unit relative scale and zero trace loss.

### Conditional deviations and projection stability

[ConditionalScreening](../../TMO/Reparametrization/ModerateDeviations/ConditionalScreening.lean) implements `eq: exact screening pair parameters` and `eq: null moderate deviation standardization`. At fixed primary vectors, the conditional shift and scale are expressed in terms of the rotated weights. `ScreeningRows.moderate` proves both signed tail limits after standardization, allowing arbitrary varying ordered pairs and vectors satisfying `GoodPrimary` eventually.

[ProjectionEvent](../../TMO/Reparametrization/ProjectionStability/ProjectionEvent.lean) intersects the event labeled `eq: null moderate deviation projection event` with the probability-one conditions from part (i). On that event the pair scale tends to one and the correlation tends to zero. [ConditionalRate](../../TMO/Reparametrization/ModerateDeviations/ConditionalRate.lean) uses the two high-level rates separately to control the standardized shift and the size of the two adjusted levels. The sign of the conditional shift is retained when taking the upper and lower tails.

[UnconditionalRate](../../TMO/Reparametrization/ModerateDeviations/UnconditionalRate.lean) uses the exceptional power equal to one plus the target exponent. It applies the conditional probability sandwich on the disjoint union of primary-vector events and then on the disjoint union of null pairs. The resulting `EndpointRates.endpoint_of_stability` uses [ModelArray.ProjectionStability](../../TMO/Reparametrization/ProjectionStability/ProjectionStability.lean). This hypothesis records the uniform little-o estimate with each fixed positive power and one constant across pairs.

[CenteredBounds](../../TMO/Shared/Covariance/CenteredBounds.lean) and [PrimaryTails](../../TMO/Reparametrization/ProjectionStability/PrimaryTails.lean) bound the centered covariance entries and the variances of the two primary coordinates and their covariance images. [PrimaryEvent](../../TMO/Reparametrization/ProjectionStability/PrimaryEvent.lean) combines the four tails with a lower bound on the primary squared norm. [PrimaryPerturbation](../../TMO/Reparametrization/ProjectionStability/PrimaryPerturbation.lean) bounds the exact projection change on this event. [NullProjection](../../TMO/Reparametrization/ProjectionStability/NullProjection.lean) proves the required probability bound, with one constant per power for all null pairs.

### Combining the two parts

[Reparametrization](../../TMO/Reparametrization.lean#L38) combines the ray and the endpoint into `TMO.reparametrization`. The first conjunct is a finite statement for every admissible law. The second quantifies over arrays of laws, filters and fixed positive indices. The endpoint scale uses twice the index times the auxiliary block squared Frobenius norm divided by the squared auxiliary dimension, times the log inverse variance, all under the square root. Its eventual positivity justifies the ratio formulation. The [independent example](../../examples/Independent.lean) applies both conjuncts to Gaussian data, including the case of an arbitrary fixed positive index in the limit.

## Relation to the manuscript

The formal proof integrates over an independent oracle array at each fixed primary vector. The final uniformity argument uses arbitrary varying null pairs and filters.

## Reusable ELU inputs

[L2 · Gaussian regression on a possibly singular vector](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/L2-muirhead.md) · [P19 · Atomlessness by conditioning and Gaussian products](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P19-gaussian-atomless.md) · [L3 · Gärtner–Ellis with a quadratic limit](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/L3-gartner-ellis.md) · [P25 · Moderate deviations of weighted products](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P25-weighted-moderate.md) · [P27 · Moderate deviations of Gaussian Gram averages](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P27-weighted-gram.md) · [P22 · Inverting uniform logarithmic tail estimates](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/results/P22-log-tail-inversion.md)

## Checked examples

[Independent](../../examples/Independent.lean) · [Estimator](../../examples/Estimator.lean)
