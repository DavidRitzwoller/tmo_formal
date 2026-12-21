# Model and estimator

[Results](RESULTS.md) · [Proof dependencies](DEPENDENCIES.md)

## Observations

The [model](../TMO/Model/Model.lean) has $n$ units and $d+1$ jointly Gaussian outcomes. Outcome zero is primary. Each outcome has a common mean across units. The covariance of two observations equals the product of their unit and outcome correlations.

- Both correlation matrices have eigenvalues in a fixed interval $[c,C]$ with $c>0$.
- Each unit has at most $s$ nonzero off-diagonal correlations, where $1\le s<n-1$.
- The [variance of the primary sample mean](../TMO/Model/Moments.lean), $V_n$, equals the sum of all unit correlations divided by $n^2$. Each absolute row sum divided by $n$ is at most $C V_n$.

## Section 4 estimator

1. Center each outcome and regress each centered auxiliary outcome on the centered primary outcome.
2. For each ordered pair of units, average the $d$ auxiliary residual products. Select the pair if the absolute average is at least $\delta$.
3. Sum the centered primary products over selected pairs, including selected diagonal entries, and divide by $n^2$.

The [estimator](../TMO/Model/Estimator.lean) uses the same rule for any choice of primary outcome. The [population oracle](../TMO/Shared/GaussianRepresentation/PopulationOracle.lean) uses population means and slopes for screening and empirical centering for primary products.

The [feasible set](../TMO/Model/Thresholds.lean) $\Delta_{n,d}(\eta)$ consists of nonnegative thresholds for which each pair with zero unit correlation has selection probability at most $V_n^\eta$. Its infimum is $\underline\delta_{n,d}(\eta)$.

The reference variance $v_0^{(d)}$ is the squared Frobenius norm of the auxiliary covariance block before regression divided by $d^2$. The [Gaussian bias approximation](../TMO/Model/Risk.lean) $B_{n,d}(\delta)$ subtracts the null selection probability in each pairwise score. Risk is root mean squared error divided by $V_n$.

## Rates

In [arrays of laws](../TMO/Model/Asymptotics.lean), $n,d\to\infty$ along an arbitrary filter with common model bounds. Uniform comparison constants are fixed before the array, filter and threshold.

| Condition | Additional assumptions | Results |
|---|---|---|
| [`EndpointRates`](../TMO/Model/Asymptotics.lean) | $s/n\to0$, $dV_n^2\log(V_n^{-1})\to0$, $\log(V_n^{-1})/d\to0$ | [Lemma 4.1(ii)](proofs/Reparametrization.md), [Theorem 5.2](proofs/EndpointEstimationConsistency.md) with a [pilot](../TMO/EndpointEstimationConsistency.lean) |
| [`BiasRates`](../TMO/Model/BiasRates.lean) | $dV_n^{1+\eta}\log(V_n^{-1})+s\sqrt d/n\to0$ | [Lemma 4.2](proofs/BiasApproximation.md), [Lemma 4.3](proofs/StandardDeviationBound.md), [Theorem 4.1](proofs/RiskApproximation.md) |
| [`MinimaxRates`](../TMO/Minimax/MinimaxRates.lean) | $s\to\infty$, $s\sqrt d/n\to0$ | [Theorem 4.2(i)](proofs/MinimaxOptimality.md) |
| [`MinimaxEndpointRates`](../TMO/Minimax/MinimaxRates.lean) | Part (i) and $d(s/n)^2\log(n/s)\to0$, $\log(n)/d\to0$ | [Theorem 4.2(ii)](proofs/MinimaxOptimality.md) |
| [`RegretRates`](../TMO/Regret/Grid/RegretGrid.lean) | Signed tail balance and $\mathcal R_{n,d}(s)\to0$ | [Theorem 5.1](proofs/ConsistentRegretMinimization.md) |

**Examples** [Ties and diagonal entries](../examples/Estimator.lean) · [Independent observations](../examples/Independent.lean) · [Growing sparsity](../examples/MinimaxOptimality.lean)
