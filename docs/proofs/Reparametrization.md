# Lemma 4.1 · Reparametrization

[`TMO.reparametrization`](../../TMO/Reparametrization.lean#L38) · [Model](../MODEL.md) · [All results](../RESULTS.md) · [Dependencies](../DEPENDENCIES.md)

Manuscript label `lem: selected set characterization`

**(i)** For $n\ge3$, $d\ge2$ and $\eta\ge0$, $\Delta_{n,d}(\eta)=[\underline\delta_{n,d}(\eta),\infty)$.

**(ii)** For each fixed $\eta>0$ under [`EndpointRates`](../../TMO/Model/Asymptotics.lean),

$$
\frac{\underline\delta_{n,d}(\eta)}
{\sqrt{2\eta v_0^{(d)}\log(V_n^{-1})}}\to1.
$$

## Closed ray

1. [Gaussian regression](../../TMO/Shared/GaussianRepresentation/Oracle.lean) ([ELU L2](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/L2-muirhead.md)) gives an oracle array independent of the centered primary vector. The feasible residuals are its [projection](../../TMO/Shared/Projection/Projection.lean). A zero projection row would force two observations outside the row to coincide, an event of probability zero.
2. Conditional on the primary vector, one rotated Gaussian product has no atoms ([ELU P19](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P19-gaussian-atomless.md)) and is independent of the remaining products. [Continuity of the selection probabilities](../../TMO/Reparametrization/ScreeningContinuity.lean) and monotonicity give the closed ray, including $\eta=0$.

## Endpoint

1. The [auxiliary covariance comparison](../../TMO/Shared/Covariance/AuxiliaryScales.lean) bounds the relative change in $v_0^{(d)}$ after regression by a constant times $1/d$.
2. [Centered covariance bounds](../../TMO/Shared/Covariance/CenteredBounds.lean), [Gaussian tails](../../TMO/Reparametrization/ProjectionStability/PrimaryTails.lean) and a [lower bound on the primary squared norm](../../TMO/Reparametrization/ProjectionStability/PrimaryEvent.lean) control the [projection error](../../TMO/Reparametrization/ProjectionStability/PrimaryPerturbation.lean). The [null-pair estimate](../../TMO/Reparametrization/ProjectionStability/NullProjection.lean) gives [`ProjectionStability`](../../TMO/Reparametrization/ProjectionStability/ProjectionStability.lean) uniformly over null pairs for each fixed positive power.
3. On the [projection event](../../TMO/Reparametrization/ProjectionStability/ProjectionEvent.lean), the pair scale tends to one and the correlation to zero. [Standardize both signed tails](../../TMO/Reparametrization/ModerateDeviations/ConditionalScreening.lean) and [bound the shift and the two cutoffs](../../TMO/Reparametrization/ModerateDeviations/ConditionalRate.lean) using the weighted Gaussian moderate deviations in [ELU L3](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/L3-gartner-ellis.md), [P25](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P25-weighted-moderate.md) and [P27](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P27-weighted-gram.md).
4. [Integrate over the primary vector](../../TMO/Reparametrization/ModerateDeviations/UnconditionalRate.lean) and bound the exceptional probability uniformly over null pairs. The [upper and lower tail comparisons](../../TMO/Reparametrization/ModerateDeviations/Inversion.lean) ([ELU P22](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/63309b8c9b7b944137a11bae3ac6cb81d1d1d677/docs/results/P22-log-tail-inversion.md)) give the endpoint limit.

**Examples** [Independent](../../examples/Independent.lean) · [Estimator](../../examples/Estimator.lean)
