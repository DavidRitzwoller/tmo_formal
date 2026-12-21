# Main results

[Model and notation](MODEL.md) · [Proof dependencies](DEPENDENCIES.md) · [Verification](VERIFICATION.md) · [Registry](../registry/results.json)

| Result and proof guide | Lean declaration | Conclusion |
|---|---|---|
| [Lemma 4.1 · Reparametrization](proofs/Reparametrization.md) | [`TMO.reparametrization`](../TMO/Reparametrization.lean#L38) | Feasible threshold ray and asymptotic endpoint. |
| [Lemma 4.2 · Bias Approximation](proofs/BiasApproximation.md) | [`TMO.bias_approximation`](../TMO/BiasApproximation.lean#L42) | Uniform error in the signed bias approximation, including $\eta=0$. |
| [Lemma 4.3 · Standard Deviation Bound](proofs/StandardDeviationBound.md) | [`TMO.standard_deviation_bound`](../TMO/StandardDeviationBound.lean#L70) | Uniform relative standard deviation bound for $0<\eta\le1$. |
| [Theorem 4.1 · Risk Approximation](proofs/RiskApproximation.md) | [`TMO.risk_approximation`](../TMO/RiskApproximation.lean#L37) | Uniform approximation to relative root mean squared error. |
| [Theorem 4.2 · Minimax Optimality](proofs/MinimaxOptimality.md) | [`TMO.minimax_optimality`](../TMO/MinimaxOptimality.lean#L72) | Two lower bounds over all measurable estimators. Part (ii) uses each law’s own endpoint. |
| [Theorem 5.1 · Consistent Regret Minimization](proofs/ConsistentRegretMinimization.md) | [`TMO.consistent_regret_minimization`](../TMO/ConsistentRegretMinimization.lean#L34) | Absolute bias and risk regret on a fixed grid of population endpoints. |
| [Theorem 5.2 · Endpoint Estimation Consistency](proofs/EndpointEstimationConsistency.md) | [`TMO.endpoint_estimation_consistency`](../TMO/EndpointEstimationConsistency.lean#L63) | Relative consistency of the endpoint estimated from sample quartiles and a pilot. |

Import `TMO` for all seven results or a [single module](../TMO/README.md) for one proof.
