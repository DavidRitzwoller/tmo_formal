# Model, estimator and rates

[Results](RESULTS.md) · [Proof dependencies](DEPENDENCIES.md)

## Observations and target

Outcome zero is the primary outcome. The remaining $d$ columns are auxiliaries. Lean writes the data as a function of the outcome index first and the unit index second. The unknown mean may vary across outcomes and is constant across units within each outcome.

The law of all entries is jointly Gaussian. The covariance of two entries factors as the product of the corresponding unit and outcome correlations. Both matrices have diagonal one and satisfy the same positive lower and finite upper quadratic form bounds. Each row of the unit matrix has at most $s$ nonzero off-diagonal entries, with $1 \le s < n-1$. The balance assumption bounds each absolute row sum divided by $n$ by a common constant times $V_n$, the sum of all signed unit correlations divided by $n^2$.

- [Estimator](../TMO/Model/Estimator.lean) implements the simplified estimator in the displays labeled `eq: baseline auxiliary covariance statistic`, `eq: baseline auxiliary covariance residuals` and `eq: V hat`. The [boundary example](../examples/Estimator.lean) retains an exact tie and then removes the last diagonal entry.
- [Model](../TMO/Model/Model.lean) uses the law of the data. The outcome-specific common means can be arbitrary. The bounds on the two quadratic forms and on absolute row sums use fixed constants across laws. The variance expression in `eq: objective` agrees with the actual variance by [Model.variance_mean](../TMO/Model/Moments.lean). This module also proves square integrability of each screened estimator. The [independent Gaussian example](../examples/Independent.lean) constructs the model and evaluates the variance for all sample sizes of at least three.
- [Risk](../TMO/Model/Risk.lean) follows `eq: risk decomposition` and `eq: risk approximation reduction`. The formal inequality holds separately for every threshold in the specified set with a common constant. Theorem 4.1 supplies the estimates of Lemmas 4.2 and 4.3 to the finite implication `Model.risk_of_bias_sd`.
- [Thresholds](../TMO/Model/Thresholds.lean) proves that every row has a null partner. The constraints are exactly those of the finite maximum, since the maximum is at most a level if and only if every entry is at most that level.

## Screening and risk

For each choice of primary outcome, center all columns and regress every other centered column on the centered primary column. Average the auxiliary residual products over the $d$ auxiliaries. A pair contributes when the absolute average is at least the threshold. The final sum uses both orders and the diagonal, with divisor $n^2$. The population version uses population means and slopes in the screening statistic. Both versions keep empirical centering of the primary products.

The feasible set $\Delta_{n,d}(\eta)$ contains the nonnegative thresholds at which every spatial null has selection probability at most $V_n^\eta$. Its infimum is the population endpoint. The Gaussian reference scale $v_0^{(d)}$ uses the squared Frobenius norm of the uncorrected auxiliary covariance block divided by $d^2$. The proof separately controls the effect of removing the primary column by regression.

The bias is signed. The risk is root mean squared error divided by $V_n$. The Gaussian approximation $B_{n,d}$ subtracts the null selection probability inside the pairwise score. The [risk definitions](../TMO/Model/Risk.lean) include both approximation rates.

## Asymptotic assumptions

[Model arrays and growth](../TMO/Model/Asymptotics.lean) allow both dimensions to vary along an arbitrary filter. The constants in the model bounds stay fixed. The uniform inequalities choose their comparison constant before the array, filter and threshold.

| Lean condition | Additional requirements beyond dimension growth | Results |
|---|---|---|
| `EndpointRates` | $s/n\to0$, $dV_n^2\log(V_n^{-1})\to0$ and $\log(V_n^{-1})/d\to0$ | Lemma 4.1(ii), Theorem 5.2 |
| [`BiasRates`](../TMO/Model/BiasRates.lean) | $dV_n^{1+\eta}\log(V_n^{-1})+s\sqrt d/n\to0$ | Lemmas 4.2 and 4.3, Theorem 4.1 |
| [`MinimaxRates` and `MinimaxEndpointRates`](../TMO/Minimax/MinimaxRates.lean) | Growth of $s$ and a dimension restriction for part (i), with two further limits for part (ii) | Theorem 4.2 |
| [`RegretRates`](../TMO/Regret/Grid/RegretGrid.lean) | Signed tail balance and the three-term regret rate | Theorem 5.1 |

The [pilot hypothesis](../TMO/EndpointEstimationConsistency.lean) in Theorem 5.2 allows dependence on the observed matrix. The [independent array](../examples/Independent.lean) verifies the assumptions in concrete regimes. The [minimax example](../examples/MinimaxOptimality.lean) covers growing sparsity.
