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
- [Thresholds](../TMO/Thresholds.lean) proves that every row has a null partner. The closed ray argument in Lemma 4.1(i) is reduced to `lem: feasible screening continuity`. The conditional statement keeps the non-atomicity obligation explicit.
