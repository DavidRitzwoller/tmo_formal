# Seven main results

[Model and notation](MODEL.md) · [Proof dependencies](DEPENDENCIES.md) · [Verification](VERIFICATION.md) · [Registry](../registry/results.json)

Each row links to the proof in manuscript order and to its compiled declaration. The seven files at the top of [TMO](../TMO) are the public entry points. Import a single file to work on one result, or import `TMO` for the complete formalization.

| Result and proof guide | Lean declaration | Scope |
|---|---|---|
| [Lemma 4.1 · Reparametrization](proofs/Reparametrization.md) | [`TMO.reparametrization`](../TMO/Reparametrization.lean#L38) | Nonempty closed ray for every nonnegative index, at least three units and at least two auxiliaries. Endpoint equivalent for each fixed positive index under the three endpoint rate conditions. |
| [Lemma 4.2 · Bias Approximation](proofs/BiasApproximation.md) | [`TMO.bias_approximation`](../TMO/BiasApproximation.lean#L42) | Uniform signed bias error over the selected thresholds, including index zero. |
| [Lemma 4.3 · Standard Deviation Bound](proofs/StandardDeviationBound.md) | [`TMO.standard_deviation_bound`](../TMO/StandardDeviationBound.lean#L70) | Uniform relative standard deviation for each fixed index in (0,1]. |
| [Theorem 4.1 · Risk Approximation](proofs/RiskApproximation.md) | [`TMO.risk_approximation`](../TMO/RiskApproximation.lean#L37) | Uniform relative root mean squared error approximation under the conditions of Lemma 4.3. |
| [Theorem 4.2 · Minimax Optimality](proofs/MinimaxOptimality.md) | [`TMO.minimax_optimality`](../TMO/MinimaxOptimality.lean#L72) | Infimum over all measurable estimators and supremum over the model class. Part (ii) uses law-specific endpoints. Both logarithmic losses must be retained. |
| [Theorem 5.1 · Consistent Regret Minimization](proofs/ConsistentRegretMinimization.md) | [`TMO.consistent_regret_minimization`](../TMO/ConsistentRegretMinimization.lean#L34) | Fixed grid of true endpoints, largest index in ties, tail balance of signed covariances, and both regret bounds at the bias oracle rate. |
| [Theorem 5.2 · Endpoint Estimation Consistency](proofs/EndpointEstimationConsistency.md) | [`TMO.endpoint_estimation_consistency`](../TMO/EndpointEstimationConsistency.lean#L63) | Empirical quartiles of all ordered covariance entries and a pilot comparable to the target with probability tending to one. The conclusion is relative convergence in probability. |

The formalization uses the simplified Section 4 estimator throughout. [Independent observations](../examples/Independent.lean) give a full sequence of admissible laws. The [minimax example](../examples/MinimaxOptimality.lean) verifies the dimension restrictions for both parts of Theorem 4.2.

The registry records the original manuscript labels. Each guide identifies the assumptions, the argument, the reusable ELU inputs and any changes to intermediate calculations. The [checks](VERIFICATION.md) distinguish proof verification from mathematical correspondence and human review.
