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
