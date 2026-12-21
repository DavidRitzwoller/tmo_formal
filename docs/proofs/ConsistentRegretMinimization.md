# Theorem 5.1 · Consistent Regret Minimization

[`TMO.consistent_regret_minimization`](../../TMO/ConsistentRegretMinimization.lean#L34) · [Model](../MODEL.md) · [All results](../RESULTS.md) · [Dependencies](../DEPENDENCIES.md)

Manuscript label `thm: relative bias regret`

## Statement and assumptions

Fix a strictly increasing grid of at least two indices in $(0,1]$. Assume the signed tail condition `Model.NonPositive` and the convergence to zero of

$$
\mathcal R_{n,d}(s)=\sqrt{dV_n}\log^{3/2}(V_n^{-1})
+\frac{\log(V_n^{-1})}{\sqrt d}+\sqrt{\frac{s\sqrt d}{n}}.
$$

The selector uses the population endpoints. Relative excess absolute bias and excess relative risk are both $O_p(V_n^{\eta_{k^\star}/2}+\mathcal R_{n,d}(s))$. The exponent uses the **absolute-bias optimizer** in both statements. The second benchmark is the minimum of grid risk. Ties go to the greatest index.

The argument first reduces the two conclusions to simultaneous calibration. It then compares the population bank with a common screen and transfers the bounds to feasible outcomes.

## Proof

The [grid](../../TMO/Regret/Grid/RegretGrid.lean) and [selector](../../TMO/Regret/Selector/Selector.lean) define the two oracle indices separately. The biases and risks are deterministic functions evaluated at random indices.

### Grid, signed bias and sample correlations

[RegretGrid](../../TMO/Regret/Grid/RegretGrid.lean) fixes a strictly increasing grid of at least two indices in (0,1]. The signed-tail assumption includes equality at each cutoff. [Selector](../../TMO/Regret/Selector/Selector.lean) uses the true endpoints, the sample correlations and the Section 4 estimator with each possible primary outcome. Both the selector and the absolute bias optimizer choose the greatest index in a tie. The grid minimum of relative RMSE is attained. The [example](../../examples/RegretGrid.lean) checks a tie on a two-point grid and verifies the signed-tail condition for nonnegative correlations.

[RegretRates](../../TMO/Regret/Grid/RegretRates.lean) derives the Lemma 4.2 regime from the three-term regret rate. [SignedBias](../../TMO/Regret/Grid/SignedBias.lean) proves display `eq: negative bias approx` by summing the increments of the Gaussian tail difference, using ELU's signed-tail and power lemmas. [GridBias](../../TMO/Regret/Grid/GridBias.lean) applies Lemma 4.2 to control the positive part of the bias simultaneously over the grid.

[ResidualNonzero](../../TMO/Regret/Selector/ResidualNonzero.lean) conditions on the primary vector and shows that a projected Gaussian coordinate has positive variance. [SampleSeparation](../../TMO/Regret/Selector/SampleSeparation.lean) proves both conclusions of `lem: fixed bank sample correlation normalization`. For the second conclusion, ELU P126 computes second moments of the same quadratic products. A union bound suffices since dV tends to zero. This step does not need the sharper intermediate exponential concentration rate.

### The calibration argument

[BankOracle](../../TMO/Regret/OracleBank/BankOracle.lean) keeps the population residuals inside the screening rule and the empirically centered observations in the quadratic form. It applies ELU P127 to the independent population screen, including the case of zero conditional variance. The [example](../../examples/BankOracle.lean) verifies the cancellations at threshold zero.

[RegretReduction](../../TMO/Regret/Calibration/RegretReduction.lean) proves both regret conclusions conditional on joint score and variance bounds. [BankCalibration](../../TMO/Regret/Calibration/BankCalibration.lean) supplies this implication from `ModelArray.BankBounds` by the fixed multiplier argument. The inputs consist of the anchor error, the oracle contrast, the centered transfer error and the standard deviation comparison. The final argument supplies all four inputs from the model and the three-term regret rate.

### A common screen and block comparisons

[BlockScreen](../../TMO/Regret/OracleBank/BlockScreen.lean) implements the common residual Gram matrix of `eq: fixed bank common gaussian representation`. Selected columns remain as zeros, with normalization d+1−m. The singleton identity recovers the original oracle exactly. [AnchorIndependence](../../TMO/Regret/OracleBank/AnchorIndependence.lean) applies ELU P132 to the common screen and to the change of screen for a held-out outcome. [AnchorMoments](../../TMO/Regret/OracleBank/AnchorMoments.lean) identifies the resulting mean square with the quadratic cost. See the [two-outcome comparison](../../examples/BankBlocks.lean).

[BankBlocks](../../TMO/Regret/OracleBank/BankBlocks.lean) reduces the population bank mean and dispersion loss to a screen-change cost and the variance of the common quadratic form by ELU P130–P131. The averaging uses cyclic blocks, so every positive block size at most d is allowed. [BankRegime](../../TMO/Regret/OracleBank/BankRegime.lean) obtains the endpoint and row norm conditions from Theorem 5.1's stated rate and Lemma 4.1.

[AnchorSelection](../../TMO/Regret/SelectionComparison/AnchorSelection.lean) and [AnchorCrossing](../../TMO/Regret/SelectionComparison/AnchorCrossing.lean) compare the primary and block screens in the proof of `lem: fixed bank selection matrix comparisons`. The common Gaussian representation retains all columns, with held-out columns zeroed by population regression. [BankRateBounds](../../TMO/Regret/OracleBank/BankRateBounds.lean) and [CrossingWidth](../../TMO/Regret/SelectionComparison/CrossingWidth.lean) control the change in the statistic and the normalization. For the single-screen comparison ELU P133–P135 condition on one Gaussian row and compare adjacent intervals. This gives an arbitrary small multiple of the null selection probability plus a constant times the squared regret rate. It suffices for the expected quadratic cost. The stronger intermediate relative crossing estimate is not asserted here. See the [null-pair example](../../examples/AnchorCrossing.lean).

[AnchorCounts](../../TMO/Regret/SelectionComparison/AnchorCounts.lean) counts every supported entry, including the diagonal, and uses the relative crossing bound on the null pairs. [BankTrace](../../TMO/Regret/SelectionComparison/BankTrace.lean) identifies the mean of the conditional trace and bounds its variance by summing the four possible spatial cross connections. [AnchorCost](../../TMO/Regret/SelectionComparison/AnchorCost.lean) bounds the expected quadratic cost under the original normalization using ELU P136. The trace term uses the two individual variances and the squared difference in expected traces. This avoids needing the joint crossing estimate for that term.

[AnchorEnergy](../../TMO/Regret/SelectionComparison/AnchorEnergy.lean) bounds the squared anchor error by the block loss plus the trace error with explicit constants. [BankApproximation](../../TMO/Regret/OracleBank/BankApproximation.lean) chooses the block size and tolerance before taking limits. The [example](../../examples/BankApproximation.lean) gives both the normalized trace bound and an application on the full grid. The next steps compare the null probability with the realized scale and transfer the bound to the feasible estimator.

### Contrasts and the population scale

[BankMoments](../../TMO/Regret/OracleBank/BankMoments.lean) derives the first and second moments for each primary choice. The second moment about the original oracle mean includes the change in the mean trace. [BankContrast](../../TMO/Regret/OracleBank/BankContrast.lean) applies the weighted contrast bound with the original sample correlation denominator. [ContrastProbability](../../TMO/Regret/OracleBank/ContrastProbability.lean) obtains the simultaneous contrast bound and an anchor bound at the square root of the null probability, with an arbitrarily small coefficient. See the [integrated conditional variance example](../../examples/BankContrast.lean).

[OutcomeOrder](../../TMO/Regret/Selector/OutcomeOrder.lean) relabels the Gaussian model and gives the exact feasible and population estimates with any primary outcome. [TransferMean](../../TMO/Regret/FeasibleTransfer/TransferMean.lean) uses the conditional mean calculation from Lemma 4.3 in the proof of `lem: fixed bank feasible oracle conditional moments`, part (i). The zero exponent gives a sufficient bound for every nonnegative cutoff, including the cutoff chosen before relabeling. [CoupledScreen](../../TMO/Regret/FeasibleTransfer/CoupledScreen.lean) evaluates both screens using one population residual array and proves `eq: fixed bank feasible oracle exact difference`. See the [relabeling example](../../examples/OutcomeOrder.lean).

[BankLevels](../../TMO/Regret/Calibration/BankLevels.lean) converts the limit in Lemma 4.1(ii) to the threshold normalized by the Schur-complement scale for the weighted Gaussian products in `eq: fixed bank shared index moderate deviations`.

[SharedSelection](../../TMO/Regret/Calibration/SharedSelection.lean) follows the signed-sum rotation and the two weighted Gaussian moderate deviations in `eq: fixed bank independent shared index probability` and `eq: fixed bank shared index moderate deviations` (ELU P139). The two absolute tails group the four signed tails. [BankScaleLower](../../TMO/Regret/Calibration/BankScaleLower.lean) and [ScaleProbability](../../TMO/Regret/Calibration/ScaleProbability.lean) apply the count, squared row count and double-centering bounds (P138). The estimates count exceptional pairs and triples by sparsity. The variance bound counts possible neighbors of each pair. This gives a finite alternative between small marginal probability and large projected variance, with the original n⁻² scale for the standard deviation.

### Feasible transfer and repeated indices

[TransferExpansion](../../TMO/Regret/FeasibleTransfer/TransferExpansion.lean) applies the conditional covariance identity for coupled selections (P140) and retains all four products of indicator endpoints. [TransferClasses](../../TMO/Regret/FeasibleTransfer/TransferClasses.lean) proves the ordered-index partition in `lem: fixed bank feasible oracle covariance inputs`. Equal off-diagonal pairs include both orders. Equal diagonal pairs are counted with all other diagonal contributions. The sum of the four bounds implies `ModelArray.TransferVarianceBounds`.

[TransferContrast](../../TMO/Regret/FeasibleTransfer/TransferContrast.lean) bounds the difference of the two penalties by weighted contrasts of the coupled errors. [TransferProbability](../../TMO/Regret/FeasibleTransfer/TransferProbability.lean) gives the common grid bound and transfers the primary standard deviation. [BankBounds](../../TMO/Regret/Calibration/BankBounds.lean) combines these estimates with the population bank conditional on `ModelArray.TransferBounds`, which follows from the variance input above. See the [ordered shared-index sum and conditional calibration example](../../examples/TransferClasses.lean).

[TransferLoad](../../TMO/Regret/FeasibleTransfer/TransferLoad.lean) and [TransferBlock](../../TMO/Regret/FeasibleTransfer/TransferBlock.lean) bound the mixed and fitted covariances by the local row quantities from `eq: fixed bank anchor covariance geometry`. [TransferRegime](../../TMO/Regret/FeasibleTransfer/TransferRegime.lean) derives the diagonal scale and tail conditions uniformly over the grid and the reordered columns. [TransferCrossing](../../TMO/Regret/FeasibleTransfer/RepeatedIndices/TransferCrossing.lean), [TransferCoefficient](../../TMO/Regret/FeasibleTransfer/RepeatedIndices/TransferCoefficient.lean) and [TransferRepeated](../../TMO/Regret/FeasibleTransfer/RepeatedIndices/TransferRepeated.lean) bound the first two contributions of `lem: fixed bank feasible oracle covariance inputs` at the required aggregate rate (ELU P141–P143). For distinct equal pairs the uniform part of the Gaussian band estimate suffices. The product of the first two regret terms pays for the resulting square-root term, so we do not assert the sharper probability-weighted intermediate display. [The grid example](../../examples/TransferRepeated.lean) adds both contributions.

### Three distinct rows

[TransferEndpoint](../../TMO/Regret/FeasibleTransfer/ThreeRows/TransferEndpoint.lean) computes the mixed difference of the four Gaussian selection covariances in `eq: gaussian endpoint covariance matrices`, using the original unit covariance. ELU P144–P150 give the joint Fourier expansion, sign cancellations and control of the two marginal changes in Part (i) of `lem: gaussian threshold endpoint covariance bounds`. The proof inverts the transform on the strict complementary square and uses the crossing estimate outside the local neighborhood. [TransferThreshold](../../TMO/Regret/FeasibleTransfer/ThreeRows/TransferThreshold.lean) and [TransferTripleCost](../../TMO/Regret/FeasibleTransfer/ThreeRows/TransferTripleCost.lean) pay for integrating over the square via Lemma 4.1(ii) and the logarithmic factor in the regret rate.

[TransferCorrection](../../TMO/Regret/FeasibleTransfer/ThreeRows/TransferCorrection.lean) cancels the common coefficient times the variance of the removed component in the unrestricted sum. [TransferTripleSum](../../TMO/Regret/FeasibleTransfer/ThreeRows/TransferTripleSum.lean) sums the remainder using ELU P151 and the absolute row bound. [TransferTriple](../../TMO/Regret/FeasibleTransfer/ThreeRows/TransferTriple.lean) proves the required aggregate rate for exactly three distinct rows in `lem: fixed bank feasible oracle covariance inputs`. The [example](../../examples/TransferTriple.lean) covers all repeated indices and isolates the contribution of four distinct rows.

### Four distinct rows

[TransferFour](../../TMO/Regret/FeasibleTransfer/FourRows/TransferFour.lean) identifies the variance contribution on four distinct rows. ELU P152–P158 give the endpoint rectangle bound. At identity margins the proof averages row signs in the Gaussian chaos expansion and differences the tensor powers by inserting a single finite change. The four single-entry rectangles retain the transformed cross entries in the original order. At general margins the proof compares the two marginal scores at different cross blocks. It uses the small and large within-pair correlation cases separately.

ELU P159–P161 subtract these corrections on all ordered tuples. The unrestricted sum vanishes by centering before taking expectations. The repeated-label completions cost at most five times the sample size per distinct pair. The large-load event is bounded by a cubic moment. The absolute row sums and the first three weighted moments give the bound by a constant times d V³, uniformly over thresholds. This implies the rate in the last display of `lem: fixed bank feasible oracle covariance inputs`.

### Uniform calibration on the grid

[TransferVariance](../../TMO/Regret/FeasibleTransfer/TransferVariance.lean) adds the four cases with a common coefficient for every primary column and grid index. [Theorem 5.1](../../TMO/ConsistentRegretMinimization.lean#L34) then uses the simultaneous calibration event. Both conclusions keep the exponent of the absolute-bias optimizer, including in the comparison to minimum risk. The [two-point example](../../examples/ConsistentRegretMinimization.lean) expands the choice and the risk benchmark.

The [independent array](../../examples/Independent.lean) with n = m⁴, d = m² and s = 1 satisfies the signed and rate hypotheses of Theorem 5.1. The example derives the risk regret conclusion for any fixed admissible grid.

## Relation to the manuscript

Second moments suffice for sample correlation separation. The block argument averages cyclic translates. A single-screen estimate, separate trace variance bounds and the difference of mean traces control the anchor cost. The three-row comparison uses Fourier inversion on the complementary square. The four-row comparison uses finite tensor changes.

## Reusable ELU inputs

[Greatest finite optimizers](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P119-finite-optimizer.md) · [Monotone scores and signed tails](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P120-signed-tails.md) · [Stochastic order on varying sample spaces](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P122-stochastic-order.md) · [Regret bounds from calibrated finite scores](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P123-calibrated-choice.md) · [Weighted root mean squares](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P124-weighted-rms.md) · [Sample correlation and covariance concentration](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P126-sample-correlation.md) · [Open-square comparisons by Fourier inversion](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P148-rectangle-comparison.md) · [Finite changes of even tensor interactions](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P152-signed-insertion.md)

## Checked examples

[RegretGrid](../../examples/RegretGrid.lean) · [BankOracle](../../examples/BankOracle.lean) · [BankBlocks](../../examples/BankBlocks.lean) · [BankContrast](../../examples/BankContrast.lean) · [TransferClasses](../../examples/TransferClasses.lean) · [TransferRepeated](../../examples/TransferRepeated.lean) · [TransferTriple](../../examples/TransferTriple.lean) · [ConsistentRegretMinimization](../../examples/ConsistentRegretMinimization.lean) · [Independent](../../examples/Independent.lean)
