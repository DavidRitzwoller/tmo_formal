# Earlier imports

[All results](RESULTS.md) · [Proof map](DEPENDENCIES.md) · [ELU import changes](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/docs/MIGRATION.md)

The seven result modules and theorem names keep their previous spelling. Supporting modules live with the argument where they first enter. To replace an old `import TMO.X`, find `X` in the paper table below. A path such as `TMO/Model/Estimator.lean` gives the import `TMO.Model.Estimator`.

## Calculations previously in ELU

The original family numbers below refer to the [earlier library revision](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/tree/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results). Some of those families still contain general results in ELU. The specialized declarations listed below use the same names after replacing the initial `ELU.` with `TMO.`. For a lemma on an ELU type use the qualified name, for example `TMO.GaussianArray.residual_selection_comparison`. The matching, threshold and index calculations are now checked as part of this paper.

| Calculation | Earlier families | Current source |
|---|---|---|
| Repeated indices, sparse completions and paired interactions | [P80](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P80-gram-block-marginals.md), [P85](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P85-sparse-triple.md), [P96](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P96-sparse-cross-sums.md), [P97](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P97-cross-interaction.md) | [Shared/PairSums](../TMO/Shared/PairSums) |
| Random reference bound for a rare pair | [P65](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P65-gaussian-gram-reference.md) | [Bias/RarePairs](../TMO/Bias/RarePairs) |
| Moments of the matching form and its Laplace series | [P101](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P101-matching-coefficients.md), [P104](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P104-matching-laplace.md) | [Minimax/MatchingExperiment/Coefficients](../TMO/Minimax/MatchingExperiment/Coefficients) |
| Residual covariance, comparison and row restriction | [P106](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P106-matching-experiment.md), [P108](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P108-matching-layers.md), [P111](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P111-matching-distance.md), [P112](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P112-matching-restriction.md) | [Minimax/MatchingExperiment](../TMO/Minimax/MatchingExperiment) |
| Mask, prior and distance of the induced laws | [P111](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P111-matching-distance.md) | [Minimax/MatchingExperiment/Priors](../TMO/Minimax/MatchingExperiment/Priors) |
| Testing bound, amplitude and limiting distance | [P114](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P114-matching-minimax.md), [P116](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P116-matching-convergence.md) | [Minimax/LowerBound](../TMO/Minimax/LowerBound) |
| Penalty gap, calibration and contrast loss | [P125](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P125-penalty-gap.md), [P137](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P137-random-contrasts.md) | [Regret/Calibration](../TMO/Regret/Calibration) |
| Replacing a block of selected quadratic forms | [P131](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P131-matrix-choice.md) | [Regret/OracleBank](../TMO/Regret/OracleBank) |
| Two residual selection rules and their costs | [P135](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P135-threshold-crossing.md), [P136](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P136-selection-cost.md), [P138](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P138-selection-energy.md) | [Regret/SelectionComparison](../TMO/Regret/SelectionComparison) |
| Covariance endpoints and the change of a shared Gram event | [P150](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P150-shared-gram-transfer.md) | [Regret/FeasibleTransfer](../TMO/Regret/FeasibleTransfer) |
| Width, diagonal terms and changes of selection | [P143](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P143-gram-selection-bound.md) | [Regret/FeasibleTransfer/RepeatedIndices](../TMO/Regret/FeasibleTransfer/RepeatedIndices) |
| Joint Fourier expansion and sign symmetries | [P147](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P147-gram-pair-taylor.md), [P149](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P149-shared-cosine.md) | [Regret/FeasibleTransfer/ThreeRows/Fourier](../TMO/Regret/FeasibleTransfer/ThreeRows/Fourier) |
| Threshold indicators with one shared row | [P150](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P150-shared-gram-transfer.md), [P151](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P151-weighted-triple.md) | [Regret/FeasibleTransfer/ThreeRows](../TMO/Regret/FeasibleTransfer/ThreeRows) |
| Cross terms under sign changes | [P153](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P153-identity-interaction.md) | [Regret/FeasibleTransfer/FourRows/Signs](../TMO/Regret/FeasibleTransfer/FourRows/Signs) |
| Changes of the two marginal laws | [P154](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P154-marginal-rectangle.md) | [Regret/FeasibleTransfer/FourRows/Margins](../TMO/Regret/FeasibleTransfer/FourRows/Margins) |
| Single-entry corrections and covariance rectangles | [P155](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P155-single-rectangle.md), [P156](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P156-pair-rectangle.md), [P157](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P157-pair-rectangle-rate.md) | [Regret/FeasibleTransfer/FourRows/Rectangles](../TMO/Regret/FeasibleTransfer/FourRows/Rectangles) |
| Four-row identities and local covariance estimates | [P158](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P158-gram-pair-rectangle.md) | [Regret/FeasibleTransfer/FourRows](../TMO/Regret/FeasibleTransfer/FourRows) |
| Sum over positions and complete the index restrictions | [P159](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P159-quad-rate.md), [P160](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P160-positional-rate.md) | [Regret/FeasibleTransfer/FourRows/Sums](../TMO/Regret/FeasibleTransfer/FourRows/Sums) |
| Clipping error and the four-row rate | [P161](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P161-gram-four-rate.md) | [Regret/FeasibleTransfer/FourRows/Clipping](../TMO/Regret/FeasibleTransfer/FourRows/Clipping) |
| Logarithm and product of the two estimated scales | [P170](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/docs/results/P170-log-product-scale.md) | [Endpoint](../TMO/Endpoint) |

### Where each declaration moved

Expand an argument to find the previous module and the names now defined in TMO. The lists include the named helpers and definitions. Generated declarations are omitted.

<details>
<summary>Random reference bound for a rare pair</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.GaussianGramReference` | [GaussianGramReference](../TMO/Bias/RarePairs/GaussianGramReference.lean) | `gaussianGramTail_reference` |

</details>

<details>
<summary>Logarithm and product of the two estimated scales</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.LogProductScale` | [LogProductScale](../TMO/Endpoint/LogProductScale.lean) | `probability_log_product_scale` |

</details>

<details>
<summary>Moments of the matching form and its Laplace series</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Analysis.MatchCoefficient` | [MatchCoefficient](../TMO/Minimax/MatchingExperiment/Coefficients/MatchCoefficient.lean) | `matchForm_shuffle`, `matchCoeff_pure`, `matchCoeff_bound`, `pairLeft`, `pairRight`, `matchCoeff` |
| `ELU.Analysis.MatchingTrace` | [MatchingTrace](../TMO/Minimax/MatchingExperiment/Coefficients/MatchingTrace.lean) | `matchTrace_pure`, `matchTrace_bound`, `matchTrace_mean`, `doubleLetter`, `matchTrace` |
| `ELU.Probability.MatchingChaos` | [MatchingChaos](../TMO/Minimax/MatchingExperiment/Coefficients/MatchingChaos.lean) | `matchingChaos_first`, `matchingChaos_wick`, `matchingChaos_bound`, `matchingChaos` |
| `ELU.Probability.MatchingLaplace` | [MatchingLaplace](../TMO/Minimax/MatchingExperiment/Coefficients/MatchingLaplace.lean) | `MatchingLaplace.memLp`, `MatchingLaplace.signed_series`, `matchingSeries_bound`, `MatchingLaplace.test`, `MatchingLaplace.event`, `MatchingLaplace`, `matchingSeries` |

</details>

<details>
<summary>Residual covariance, comparison and row restriction</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.MatchingBackground` | [MatchingBackground](../TMO/Minimax/MatchingExperiment/MatchingBackground.lean) | `matching_background` |
| `ELU.Probability.MatchingExperiment` | [MatchingExperiment](../TMO/Minimax/MatchingExperiment/MatchingExperiment.lean) | `matchingExperiment_probability`, `matchingExperiment_transform`, `matchingExperiment_real`, `matchingExperiment_event`, `matchingExperiment`, `matchingCost` |
| `ELU.Probability.MatchingLayers` | [MatchingLayers](../TMO/Minimax/MatchingExperiment/MatchingLayers.lean) | `residualLayer_lower`, `matchingLayers_common`, `matchingLayers_event` |
| `ELU.Probability.MatchingPrincipal` | [MatchingPrincipal](../TMO/Minimax/MatchingExperiment/MatchingPrincipal.lean) | `restrictedMatchingCov_diag`, `restrictedMatchingCov_sparse`, `restrictedMatchingCov_row`, `restrictedMatchingCov_lower`, `restrictedMatchingCov_upper`, `restrictedMatchingCov_total`, `restrictedMatchingCov` |
| `ELU.Probability.MatchingRowSum` | [MatchingRowSum](../TMO/Minimax/MatchingExperiment/MatchingRowSum.lean) | `matchMatrix_quadratic_bound`, `matchingLayers_row`, `matchingLayers_diag`, `matchingLayers_nonneg`, `matchingLayers_sparse`, `matchingLayers_shift`, `matchingLayers_size`, `matchingCov_lower`, `matchingCov` |
| `ELU.Probability.ResidualMatch` | [ResidualMatch](../TMO/Minimax/MatchingExperiment/ResidualMatch.lean) | `residualMatch_hermitian`, `residualMatch_mulVec`, `residualMatch_quadratic`, `residualMatch_bound`, `residualMatch_psd`, `residualMatch_array`, `residualMatch` |
| `ELU.Probability.RestrictedExperiment` | [RestrictedExperiment](../TMO/Minimax/MatchingExperiment/RestrictedExperiment.lean) | `restrictedMatchingLaw_real`, `restrictedMatchingLaw_probability`, `restrictedMatchingLaw_measurable`, `restrictedMatchingPrior_event`, `restrictedMatchingLaw` |

</details>

<details>
<summary>Mask, prior and distance of the induced laws</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.MatchingDistance` | [MatchingDistance](../TMO/Minimax/MatchingExperiment/Priors/MatchingDistance.lean) | `matchingPrior_event`, `matchingDistance` |
| `ELU.Probability.MatchingMask` | [MatchingMask](../TMO/Minimax/MatchingExperiment/Priors/MatchingMask.lean) | `matching_mask`, `matching_mask_event` |
| `ELU.Probability.MatchingPrior` | [MatchingPrior](../TMO/Minimax/MatchingExperiment/Priors/MatchingPrior.lean) | `matchingCov_psd`, `matchingLaw_probability`, `matchingLaw_measurable`, `matchingPrior_probability`, `matchingPrior_reference`, `MatchingPoint`, `matchingLaw`, `matchingPrior`, `matchingReference` |

</details>

<details>
<summary>Testing bound, amplitude and limiting distance</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.MatchingAmplitude` | [MatchingAmplitude](../TMO/Minimax/LowerBound/MatchingAmplitude.lean) | `matchingAmplitude_pos`, `matchingAmplitude_eq`, `matchingAmplitude_mass`, `matchingAmplitude_scale`, `matchingAmplitude_likelihood`, `matchingAmplitude_sq`, `matchingAmplitude_ratio`, `matchingAmplitude` |
| `ELU.Probability.MatchingConvergence` | [MatchingConvergence](../TMO/Minimax/LowerBound/MatchingConvergence.lean) | `matchingDistance_le`, `matchingDistance_eventually` |
| `ELU.Probability.MatchingMinimax` | [MatchingMinimax](../TMO/Minimax/LowerBound/MatchingMinimax.lean) | `matchingTarget_affine`, `matching_minimax`, `matchingTarget` |

</details>

<details>
<summary>Penalty gap, calibration and contrast loss</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Analysis.PenaltyCalibration` | [PenaltyCalibration](../TMO/Regret/Calibration/PenaltyCalibration.lean) | `weightedRMS_anchor`, `weightedRMS_coercive`, `score_lower_transfer`, `score_upper_transfer` |
| `ELU.Analysis.PenaltyGap` | [PenaltyGap](../TMO/Regret/Calibration/PenaltyGap.lean) | `penaltyGap_pos`, `penaltyGap_identity`, `penaltyGap_le`, `penaltyGap` |
| `ELU.Probability.ContrastLoss` | [ContrastLoss](../TMO/Regret/Calibration/ContrastLoss.lean) | `contrastLoss_nonneg`, `contrastLoss_bound`, `expected_contrastLoss`, `contrastLoss` |

</details>

<details>
<summary>Replacing a block of selected quadratic forms</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.BlockReplacement` | [BlockReplacement](../TMO/Regret/OracleBank/BlockReplacement.lean) | `MatrixChoice.block_replacement` |

</details>

<details>
<summary>Two residual selection rules and their costs</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.CommonGramBand` | [CommonGramBand](../TMO/Regret/SelectionComparison/CommonGramBand.lean) | `GaussianArray.common_gram_band` |
| `ELU.Probability.ResidualSelection` | [ResidualSelection](../TMO/Regret/SelectionComparison/ResidualSelection.lean) | `GaussianArray.residual_selection_comparison` |
| `ELU.Probability.ScreenPerturbation` | [ScreenPerturbation](../TMO/Regret/SelectionComparison/ScreenPerturbation.lean) | `GaussianArray.screen_perturbation`, `residualSelection` |
| `ELU.Probability.SelectionCost` | [SelectionCost](../TMO/Regret/SelectionComparison/SelectionCost.lean) | `SelectionMatrix.expected_cost` |
| `ELU.Probability.SelectionEnergy` | [SelectionEnergy](../TMO/Regret/SelectionComparison/SelectionEnergy.lean) | `SelectionMatrix.centered_energy`, `SelectionMatrix.energy_tail` |

</details>

<details>
<summary>Covariance endpoints and the change of a shared Gram event</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.GramEndpoint` | [GramEndpoint](../TMO/Regret/FeasibleTransfer/GramEndpoint.lean) | `gramEndpoint_psd`, `gramEndpoint_apply`, `gramRows_mix`, `GaussianArray.gramEndpoint_cov`, `GaussianArray.gramEndpoint_difference`, `gramEndpoint_one`, `gramEndpoint_mixed`, `gramRows`, `gramEndpoint` |
| `ELU.Probability.GramEndpointBound` | [GramEndpointBound](../TMO/Regret/FeasibleTransfer/GramEndpointBound.lean) | `RemovalBound.selected`, `GramRemoval.change`, `GramRemoval.between`, `gramEndpoint_margins`, `GramRemoval.shared`, `GramRemoval` |
| `ELU.Probability.SharedGramTransfer` | [SharedGramTransfer](../TMO/Regret/FeasibleTransfer/SharedGramTransfer.lean) | `sharedCost_nonneg`, `sharedGram_transfer`, `gramDifference`, `removalCov`, `sharedCost` |

</details>

<details>
<summary>Width, diagonal terms and changes of selection</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.GramDiagonalTail` | [GramDiagonalTail](../TMO/Regret/FeasibleTransfer/RepeatedIndices/GramDiagonalTail.lean) | `GaussianArray.gram_diagonal_miss`, `GaussianArray.gram_diagonal_change` |
| `ELU.Probability.GramSelectionBound` | [GramSelectionBound](../TMO/Regret/FeasibleTransfer/RepeatedIndices/GramSelectionBound.lean) | `GaussianArray.gram_selection_linear`, `GaussianArray.gram_selection_quadratic` |
| `ELU.Probability.GramWidthBound` | [GramWidthBound](../TMO/Regret/FeasibleTransfer/RepeatedIndices/GramWidthBound.lean) | `quadraticLevel_le`, `gramWidth_pos`, `gramWidth_scaled`, `gramMultiplier` |

</details>

<details>
<summary>Joint Fourier expansion and sign symmetries</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Algebra.GramPairMatrix` | [GramPairMatrix](../TMO/Regret/FeasibleTransfer/ThreeRows/Fourier/GramPairMatrix.lean) | `gramPairMatrix_hermitian`, `gramPairMatrix_bound`, `gramPairMatrix_value`, `gramPairMatrix_trace`, `gramPairMatrix` |
| `ELU.Algebra.GramPairTrace` | [GramPairTrace](../TMO/Regret/FeasibleTransfer/ThreeRows/Fourier/GramPairTrace.lean) | `GramPairGeometry.cross`, `GramPairGeometry.lower`, `GramPairGeometry` |
| `ELU.Probability.GramCosineChord` | [GramCosineChord](../TMO/Regret/FeasibleTransfer/ThreeRows/Fourier/GramCosineChord.lean) | `InCovBall.chord`, `gramCosine_chord`, `measurable_gramCosineSlope`, `gramChordConstant_nonneg`, `gramCosineSlope_bound`, `gramChordConstant` |
| `ELU.Probability.GramCosineTaylor` | [GramCosineTaylor](../TMO/Regret/FeasibleTransfer/ThreeRows/Fourier/GramCosineTaylor.lean) | `gramCosineSlope_apply`, `abs_average_re`, `gramCosine_taylor`, `gramDenominator_integrable_bound`, `gramCosine_decay`, `gramCosineSlope` |
| `ELU.Probability.GramPairCosine` | [GramPairCosine](../TMO/Regret/FeasibleTransfer/ThreeRows/Fourier/GramPairCosine.lean) | `measurable_gramComponent`, `gramPairSymbol_value`, `GaussianArray.gramPair_real`, `GaussianArray.gramCosine_eq`, `gramCosine_eq`, `measurable_gramCosine`, `gramComponent`, `gramCosine` |
| `ELU.Probability.GramPairEnvelope` | [GramPairEnvelope](../TMO/Regret/FeasibleTransfer/ThreeRows/Fourier/GramPairEnvelope.lean) | `gramPairConstant_nonneg`, `gramDenominator_prod`, `gramPair_envelope`, `gramPairConstant` |
| `ELU.Probability.GramPairScale` | [GramPairScale](../TMO/Regret/FeasibleTransfer/ThreeRows/Fourier/GramPairScale.lean) | `gramPair_scale`, `gramPairSymbol_scale`, `gramPair_scale_sq`, `gramFrequencyScale_pos`, `gramFrequencyScale_lower`, `gramFrequency_le`, `gramFrequencyScale` |
| `ELU.Probability.GramPairSymbol` | [GramPairSymbol](../TMO/Regret/FeasibleTransfer/ThreeRows/Fourier/GramPairSymbol.lean) | `gramDenominator_one`, `gramPairSymbol_lower`, `gramPairSymbol_decay`, `gramPairSymbol_bound`, `gramPairSymbol`, `gramFrequency`, `gramDenominator` |
| `ELU.Probability.GramPairTaylor` | [GramPairTaylor](../TMO/Regret/FeasibleTransfer/ThreeRows/Fourier/GramPairTaylor.lean) | `GramReference.geometry`, `gramPair_taylor`, `GramReference` |
| `ELU.Probability.GramSign` | [GramSign](../TMO/Regret/FeasibleTransfer/ThreeRows/Fourier/GramSign.lean) | `cos_gramComponent_sign`, `gramCosine_sign` |
| `ELU.Probability.SharedCosine` | [SharedCosine](../TMO/Regret/FeasibleTransfer/ThreeRows/Fourier/SharedCosine.lean) | `SharedStep.signed`, `sharedCosine_change`, `rectangleTest_gramSquare`, `sharedGramSquare_change`, `SharedStep`, `gramSquare` |
| `ELU.Probability.SharedReference` | [SharedReference](../TMO/Regret/FeasibleTransfer/ThreeRows/Fourier/SharedReference.lean) | `sharedReference_gram`, `sharedReference_identity`, `sharedSigns_sq`, `sharedSigns_preserve`, `SharedMixed.sum`, `SharedMixed.average`, `sharedTuple`, `sharedReference`, `sharedSigns`, `SharedMixed` |

</details>

<details>
<summary>Threshold indicators with one shared row</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.GramSquareEvent` | [GramSquareEvent](../TMO/Regret/FeasibleTransfer/ThreeRows/GramSquareEvent.lean) | `weightedGramEvent_compl`, `weightedGramCov_square`, `gramMargin` |
| `ELU.Probability.SharedCovariance` | [SharedCovariance](../TMO/Regret/FeasibleTransfer/ThreeRows/SharedCovariance.lean) | `sharedGramCost_nonneg`, `weightedGramCov_nonpos_threshold`, `SharedEndpoints.margin_product`, `sharedGramCov_change`, `SharedEndpoints`, `sharedGramCost` |
| `ELU.Probability.SharedMargins` | [SharedMargins](../TMO/Regret/FeasibleTransfer/ThreeRows/SharedMargins.lean) | `GramMargins.mixed`, `gramMargin_change`, `GramMargins.identity`, `GramMargins` |
| `ELU.Probability.SharedTriple` | [SharedTriple](../TMO/Regret/FeasibleTransfer/ThreeRows/SharedTriple.lean) | `sharedTriple_close` |

</details>

<details>
<summary>Cross terms under sign changes</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.CrossSigns` | [CrossSigns](../TMO/Regret/FeasibleTransfer/FourRows/Signs/CrossSigns.lean) | `signCross_cov`, `CrossRay.sign`, `paired_single_psd`, `CrossRay.single`, `pairedEventCov_sign`, `signCross` |
| `ELU.Probability.EntrySigns` | [EntrySigns](../TMO/Regret/FeasibleTransfer/FourRows/Signs/EntrySigns.lean) | `twoSign_sq`, `entrySign_orthogonal`, `CrossRay.signedBlocks`, `signedTwo_difference`, `twoSign`, `entrySign`, `signedTwo`, `crossPiece` |
| `ELU.Probability.IdentityInteraction` | [IdentityInteraction](../TMO/Regret/FeasibleTransfer/FourRows/Signs/IdentityInteraction.lean) | `pairedEventCov_signedTwo`, `identityInteraction_change` |
| `ELU.Probability.SignedBlockEvents` | [SignedBlockEvents](../TMO/Regret/FeasibleTransfer/FourRows/Signs/SignedBlockEvents.lean) | `SignedBlocks.covariances` |
| `ELU.Probability.SignedBlocks` | [SignedBlocks](../TMO/Regret/FeasibleTransfer/FourRows/Signs/SignedBlocks.lean) | `CrossDomain.ray`, `SignedBlocks.words`, `SignedBlocks.standardize`, `CrossRay`, `SignedBlocks` |

</details>

<details>
<summary>Changes of the two marginal laws</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.CrossFunctional` | [CrossFunctional](../TMO/Regret/FeasibleTransfer/FourRows/Margins/CrossFunctional.lean) | `CrossDomain.functional_change` |
| `ELU.Probability.MarginalCorner` | [MarginalCorner](../TMO/Regret/FeasibleTransfer/FourRows/Margins/MarginalCorner.lean) | `SpectralLower.corner`, `MarginalCorner.expansion`, `MarginalCorner` |
| `ELU.Probability.MarginalCross` | [MarginalCross](../TMO/Regret/FeasibleTransfer/FourRows/Margins/MarginalCross.lean) | `leftMarginalScore_zero_direction`, `rightMarginalScore_zero_direction`, `CrossDomain.left_score_change`, `CrossDomain.right_score_change` |
| `ELU.Probability.MarginalRectangle` | [MarginalRectangle](../TMO/Regret/FeasibleTransfer/FourRows/Margins/MarginalRectangle.lean) | `marginal_three_errors`, `marginalRectangle_bound`, `marginalRectangle` |

</details>

<details>
<summary>Single-entry corrections and covariance rectangles</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Algebra.RectangleRate` | [RectangleRate](../TMO/Regret/FeasibleTransfer/FourRows/Rectangles/RectangleRate.lean) | `rectangleRateConstant_nonneg`, `rectangleRate_bound`, `rectangleRateConstant` |
| `ELU.Probability.MarginalCrossChange` | [MarginalCrossChange](../TMO/Regret/FeasibleTransfer/FourRows/Rectangles/MarginalCrossChange.lean) | `CrossDomain.smoothed_change`, `MarginalCorner.cross_change` |
| `ELU.Probability.PairEnvelope` | [PairEnvelope](../TMO/Regret/FeasibleTransfer/FourRows/Rectangles/PairEnvelope.lean) | `crossSize_two`, `crossEnvelope_interaction` |
| `ELU.Probability.PairIncrement` | [PairIncrement](../TMO/Regret/FeasibleTransfer/FourRows/Rectangles/PairIncrement.lean) | `NearCross.envelope`, `PairBase.increment_coarse`, `PairBase.increment_refined`, `PairBase.increment`, `pairIncrement`, `crossEnvelope`, `pairMarginCost`, `pairIncrementBound` |
| `ELU.Probability.PairNeighborhood` | [PairNeighborhood](../TMO/Regret/FeasibleTransfer/FourRows/Rectangles/PairNeighborhood.lean) | `PairScale.ratio`, `PairScale.enlarge`, `nearCross_self`, `NearCross.abs`, `NearCross.dist`, `nearCross_euclidean`, `NearCross.bound`, `NearCross.difference`, `PairBase.corner`, `PairBase.domain`, `PairBase.identity`, `PairScale`, `PairMatrix`, `PairBase`, `NearCross` |
| `ELU.Probability.PairRectangle` | [PairRectangle](../TMO/Regret/FeasibleTransfer/FourRows/Rectangles/PairRectangle.lean) | `pairRectangle_split`, `PairBase.rectangle`, `pairRectangle`, `entryRectangles`, `pairRectangleBound` |
| `ELU.Probability.PairRectangleRate` | [PairRectangleRate](../TMO/Regret/FeasibleTransfer/FourRows/Rectangles/PairRectangleRate.lean) | `pair_noise_bound`, `pairMarginFactor_nonneg`, `pairRectangleFactor_nonneg`, `pairMarginCost_le`, `pairRectangleBound_le`, `pairMarginFactor`, `pairRectangleFactor` |
| `ELU.Probability.SingleRectangle` | [SingleRectangle](../TMO/Regret/FeasibleTransfer/FourRows/Rectangles/SingleRectangle.lean) | `PairScale.single_domain`, `entryCov_change`, `entryRectangle_bound`, `entryCov`, `entryRectangle` |

</details>

<details>
<summary>Four-row identities and local covariance estimates</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.GramEntryRectangle` | [GramEntryRectangle](../TMO/Regret/FeasibleTransfer/FourRows/GramEntryRectangle.lean) | `abs_rectangle_le_four`, `gramDifference_abs`, `gramEntryRectangle_abs`, `gramEntryRectangle_bound`, `gramEntryRectangle` |
| `ELU.Probability.GramPairBlock` | [GramPairBlock](../TMO/Regret/FeasibleTransfer/FourRows/GramPairBlock.lean) | `gramEndpoint_blocks`, `gramEndpoint_paired`, `gramDifference_rectangle`, `pairPositions` |
| `ELU.Probability.GramPairRectangle` | [GramPairRectangle](../TMO/Regret/FeasibleTransfer/FourRows/GramPairRectangle.lean) | `GramRemoval.cross`, `GramRemoval.rectangle`, `gramEntries` |
| `ELU.Probability.UnitPairGeometry` | [UnitPairGeometry](../TMO/Regret/FeasibleTransfer/FourRows/UnitPairGeometry.lean) | `unit_pair_near`, `unit_pair_base`, `PairBase.limits`, `GramRemoval.pairs` |

</details>

<details>
<summary>Sum over positions and complete the index restrictions</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Algebra.PositionalSum` | [PositionalSum](../TMO/Regret/FeasibleTransfer/FourRows/Sums/PositionalSum.lean) | `positionalSum_abs`, `positionalSum_uniform`, `quadAverage_positional`, `quadAverage_mono`, `positionalSum` |
| `ELU.Algebra.QuadRate` | [QuadRate](../TMO/Regret/FeasibleTransfer/FourRows/Sums/QuadRate.lean) | `quadRemainder_local`, `quadRemainder_repeated`, `quadAverage_moment_rate`, `quadMomentFactor` |
| `ELU.Algebra.QuadRemainder` | [QuadRemainder](../TMO/Regret/FeasibleTransfer/FourRows/Sums/QuadRemainder.lean) | `quadLinear_nonneg`, `quadQuadratic_nonneg`, `quadRemainder_cube`, `quadRemainder_nonneg`, `quadLinear_average`, `quadQuadratic_average`, `quadLinear`, `quadQuadratic`, `quadRemainder` |
| `ELU.Algebra.RepeatedCompletion` | [RepeatedCompletion](../TMO/Regret/FeasibleTransfer/FourRows/Sums/RepeatedCompletion.lean) | `repeated_completion_count`, `repeated_position_sum`, `repeated_cross_average` |
| `ELU.Algebra.WithinCross` | [WithinCross](../TMO/Regret/FeasibleTransfer/FourRows/Sums/WithinCross.lean) | `quadWithin_nonneg`, `quadAverage_swap_middle`, `row_total_sum`, `quadAverage_first_pair`, `quadAverage_within`, `quadAverage_cross_le`, `quadAverage_within_cross`, `quadWithin` |
| `ELU.Probability.PositionalIntegral` | [PositionalIntegral](../TMO/Regret/FeasibleTransfer/FourRows/Sums/PositionalIntegral.lean) | `integrable_quadAverage`, `quadPart_integral`, `quadPart_positional` |
| `ELU.Probability.PositionalRate` | [PositionalRate](../TMO/Regret/FeasibleTransfer/FourRows/Sums/PositionalRate.lean) | `quadPart_positional_rate`, `rowFourth` |
| `ELU.Probability.QuadMoments` | [QuadMoments](../TMO/Regret/FeasibleTransfer/FourRows/Sums/QuadMoments.lean) | `weighted_quadRemainder` |

</details>

<details>
<summary>Clipping error and the four-row rate</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Probability.ClippedGramEntry` | [ClippedGramEntry](../TMO/Regret/FeasibleTransfer/FourRows/Clipping/ClippedGramEntry.lean) | `gramEntryFactor_nonneg`, `clippedGramEntry_abs`, `clippedGramEntry_sum`, `GramLocal.entry_bound`, `clippedGramEntry`, `gramEntryFactor` |
| `ELU.Probability.GramCompletion` | [GramCompletion](../TMO/Regret/FeasibleTransfer/FourRows/Clipping/GramCompletion.lean) | `GramLocal.repeated`, `GramLocal.regular`, `GramLocal.exceptional` |
| `ELU.Probability.GramFourBound` | [GramFourBound](../TMO/Regret/FeasibleTransfer/FourRows/Clipping/GramFourBound.lean) | `gramFourFactor_nonneg`, `GramLocal.distinct_bound`, `GramLocal.repeated_bound`, `gramFourFactor` |
| `ELU.Probability.GramFourRate` | [GramFourRate](../TMO/Regret/FeasibleTransfer/FourRows/Clipping/GramFourRate.lean) | `gram_four_rate` |
| `ELU.Probability.LocalGram` | [LocalGram](../TMO/Regret/FeasibleTransfer/FourRows/Clipping/LocalGram.lean) | `GramLocal.scale`, `GramLocal.nonneg`, `GramLocal.gap`, `fourDistinct.cross`, `fourDistinct.pairs_injective`, `GramLocal.four_lower`, `GramLocal.removed`, `GramLocal`, `FourLoads` |

</details>

<details>
<summary>Repeated indices, sparse completions and paired interactions</summary>

| Former module | Current source | Declarations under `TMO` |
|---|---|---|
| `ELU.Algebra.EqualPairBound` | [EqualPairBound](../TMO/Shared/PairSums/EqualPairBound.lean) | `quadPart_sameOffPair_bound` |
| `ELU.Algebra.ExcludedCross` | [ExcludedCross](../TMO/Shared/PairSums/ExcludedCross.lean) | `excluded_single_sum`, `excluded_cross_sum`, `quadPart_excluded_bound` |
| `ELU.Algebra.InteractionAverage` | [InteractionAverage](../TMO/Shared/PairSums/InteractionAverage.lean) | `quadAverage_scale`, `two_row_weight_sum`, `quadAverage_two_rows`, `quadAverage_interaction` |
| `ELU.Algebra.QuadInteraction` | [QuadInteraction](../TMO/Shared/PairSums/QuadInteraction.lean) | `quadInteraction_nonneg`, `quadInteraction_shift`, `crossInteraction_two`, `crossInteraction_le_quad`, `crossSize_two_sq`, `quadInteraction` |
| `ELU.Algebra.SparseCompletion` | [SparseCompletion](../TMO/Shared/PairSums/SparseCompletion.lean) | `excludedPair_nonneg`, `excludedPair_left`, `excludedPair_right`, `sameLabel_nonneg`, `excludedPair_le`, `sum_sameLabel`, `excluded_completion_count`, `disjointZeros`, `excludedPair`, `sameLabel` |
| `ELU.Algebra.SparseCrossRate` | [SparseCrossRate](../TMO/Shared/PairSums/SparseCrossRate.lean) | `offWeight_nonneg`, `offWeight_diag`, `quadCross_offWeight`, `sum_offWeight_le`, `quadPart_excluded_rate`, `quadPart_disjoint_rate`, `offWeight` |
| `ELU.Algebra.SparseTriple` | [SparseTriple](../TMO/Shared/PairSums/SparseTriple.lean) | `sparse_triple_row`, `quadPart_diagonal_le`, `quadPart_diagonal_bound` |

</details>

## General statements retained in ELU

These declarations came from files that also contained paper calculations. They retain the `ELU` namespace. The links use the revision pinned in this checkout.

| Declaration | Current import |
|---|---|
| `ELU.InCovBall.sign` | [`ELU.Probability.Gaussian.CharacteristicFunctions.SignCovariance`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Probability/Gaussian/CharacteristicFunctions/SignCovariance.lean) |
| `ELU.abs_signCov_sub` | [`ELU.Probability.Gaussian.CharacteristicFunctions.SignCovariance`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Probability/Gaussian/CharacteristicFunctions/SignCovariance.lean) |
| `ELU.eventCov_compl_compl` | [`ELU.Probability.Conditional.EventCovariance`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Probability/Conditional/EventCovariance.lean) |
| `ELU.gaussianCoeff_norm_le` | [`ELU.Probability.Gaussian.Chaos.ProjectedChaos`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Probability/Gaussian/Chaos/ProjectedChaos.lean) |
| `ELU.matchMatrix_hermitian` | [`ELU.Algebra.Permutations.UniformMatching`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Algebra/Permutations/UniformMatching.lean) |
| `ELU.meanProjection` | [`ELU.Algebra.Projections.MeanProjection`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Algebra/Projections/MeanProjection.lean) |
| `ELU.meanProjection_hermitian` | [`ELU.Algebra.Projections.MeanProjection`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Algebra/Projections/MeanProjection.lean) |
| `ELU.meanProjection_mulVec` | [`ELU.Algebra.Projections.MeanProjection`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Algebra/Projections/MeanProjection.lean) |
| `ELU.mean_square_change` | [`ELU.Statistics.Decision.RootMeanSquare`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Statistics/Decision/RootMeanSquare.lean) |
| `ELU.projectedChaos` | [`ELU.Probability.Gaussian.Chaos.ProjectedChaos`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Probability/Gaussian/Chaos/ProjectedChaos.lean) |
| `ELU.projectedChaos_norm_le` | [`ELU.Probability.Gaussian.Chaos.ProjectedChaos`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Probability/Gaussian/Chaos/ProjectedChaos.lean) |
| `ELU.projectedChaos_wick` | [`ELU.Probability.Gaussian.Chaos.ProjectedChaos`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Probability/Gaussian/Chaos/ProjectedChaos.lean) |
| `ELU.rowGram` | [`ELU.Algebra.Matrices.RowGram`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Algebra/Matrices/RowGram.lean) |
| `ELU.signCov` | [`ELU.Probability.Gaussian.CharacteristicFunctions.SignCovariance`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Probability/Gaussian/CharacteristicFunctions/SignCovariance.lean) |
| `ELU.signCov_apply` | [`ELU.Probability.Gaussian.CharacteristicFunctions.SignCovariance`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Probability/Gaussian/CharacteristicFunctions/SignCovariance.lean) |
| `ELU.signCov_eq` | [`ELU.Probability.Gaussian.CharacteristicFunctions.SignCovariance`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Probability/Gaussian/CharacteristicFunctions/SignCovariance.lean) |
| `ELU.signCov_psd` | [`ELU.Probability.Gaussian.CharacteristicFunctions.SignCovariance`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Probability/Gaussian/CharacteristicFunctions/SignCovariance.lean) |
| `ELU.sparse_edge_weight` | [`ELU.Algebra.FiniteSums.SparseWeights`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Algebra/FiniteSums/SparseWeights.lean) |
| `ELU.sparse_two_level_row` | [`ELU.Algebra.FiniteSums.SparseWeights`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Algebra/FiniteSums/SparseWeights.lean) |
| `ELU.sqrt_sq_add_transfer` | [`ELU.Statistics.Decision.WeightedRMS`](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/19a9cc00b4c0f54e81512b29c71518b7bb3d3930/ELU/Statistics/Decision/WeightedRMS.lean) |

## Paper modules

The original module name is the last component of each path. Several shared arguments were separated during the move. The [oracle screening event](../TMO/Shared/GaussianRepresentation/OracleScreen.lean), the [block scale](../TMO/Shared/Covariance/BlockScale.lean) and the [inversion argument](../TMO/Reparametrization/ModerateDeviations/Inversion.lean) each have a dedicated file. The [population oracle](../TMO/Shared/GaussianRepresentation/PopulationOracle.lean) supplies the projection identity used by both Section 5 proofs.

<details>
<summary>Model</summary>

| Earlier import | Current import |
|---|---|
| `TMO.Asymptotics` | [`TMO.Model.Asymptotics`](../TMO/Model/Asymptotics.lean) |
| `TMO.BiasRates` | [`TMO.Model.BiasRates`](../TMO/Model/BiasRates.lean) |
| `TMO.Estimator` | [`TMO.Model.Estimator`](../TMO/Model/Estimator.lean) |
| `TMO.Model` | [`TMO.Model.Model`](../TMO/Model/Model.lean) |
| `TMO.Moments` | [`TMO.Model.Moments`](../TMO/Model/Moments.lean) |
| `TMO.Risk` | [`TMO.Model.Risk`](../TMO/Model/Risk.lean) |
| `TMO.Thresholds` | [`TMO.Model.Thresholds`](../TMO/Model/Thresholds.lean) |

</details>

<details>
<summary>Shared</summary>

| Earlier import | Current import |
|---|---|
| `TMO.AuxiliaryScales` | [`TMO.Shared.Covariance.AuxiliaryScales`](../TMO/Shared/Covariance/AuxiliaryScales.lean) |
| `TMO.CenteredBounds` | [`TMO.Shared.Covariance.CenteredBounds`](../TMO/Shared/Covariance/CenteredBounds.lean) |
| `TMO.ConditionalSelection` | [`TMO.Shared.Screening.ConditionalSelection`](../TMO/Shared/Screening/ConditionalSelection.lean) |
| `TMO.Oracle` | [`TMO.Shared.GaussianRepresentation.Oracle`](../TMO/Shared/GaussianRepresentation/Oracle.lean) |
| `TMO.OracleParameters` | [`TMO.Shared.Covariance.OracleParameters`](../TMO/Shared/Covariance/OracleParameters.lean) |
| `TMO.OracleRotation` | [`TMO.Shared.GaussianRepresentation.OracleRotation`](../TMO/Shared/GaussianRepresentation/OracleRotation.lean) |
| `TMO.OracleScales` | [`TMO.Shared.Covariance.OracleScales`](../TMO/Shared/Covariance/OracleScales.lean) |
| `TMO.PopulationOracle` | [`TMO.Shared.GaussianRepresentation.PopulationOracle`](../TMO/Shared/GaussianRepresentation/PopulationOracle.lean) |
| `TMO.Projection` | [`TMO.Shared.Projection.Projection`](../TMO/Shared/Projection/Projection.lean) |
| `TMO.ProjectionMoments` | [`TMO.Shared.Projection.ProjectionMoments`](../TMO/Shared/Projection/ProjectionMoments.lean) |
| `TMO.ScreeningLaw` | [`TMO.Shared.Screening.ScreeningLaw`](../TMO/Shared/Screening/ScreeningLaw.lean) |
| `TMO.WeightedProjection` | [`TMO.Shared.Projection.WeightedProjection`](../TMO/Shared/Projection/WeightedProjection.lean) |

</details>

<details>
<summary>Reparametrization</summary>

| Earlier import | Current import |
|---|---|
| `TMO.ConditionalRate` | [`TMO.Reparametrization.ModerateDeviations.ConditionalRate`](../TMO/Reparametrization/ModerateDeviations/ConditionalRate.lean) |
| `TMO.ConditionalScreening` | [`TMO.Reparametrization.ModerateDeviations.ConditionalScreening`](../TMO/Reparametrization/ModerateDeviations/ConditionalScreening.lean) |
| `TMO.NullProjection` | [`TMO.Reparametrization.ProjectionStability.NullProjection`](../TMO/Reparametrization/ProjectionStability/NullProjection.lean) |
| `TMO.PrimaryEvent` | [`TMO.Reparametrization.ProjectionStability.PrimaryEvent`](../TMO/Reparametrization/ProjectionStability/PrimaryEvent.lean) |
| `TMO.PrimaryPerturbation` | [`TMO.Reparametrization.ProjectionStability.PrimaryPerturbation`](../TMO/Reparametrization/ProjectionStability/PrimaryPerturbation.lean) |
| `TMO.PrimaryTails` | [`TMO.Reparametrization.ProjectionStability.PrimaryTails`](../TMO/Reparametrization/ProjectionStability/PrimaryTails.lean) |
| `TMO.ProjectionEvent` | [`TMO.Reparametrization.ProjectionStability.ProjectionEvent`](../TMO/Reparametrization/ProjectionStability/ProjectionEvent.lean) |
| `TMO.ProjectionStability` | [`TMO.Reparametrization.ProjectionStability.ProjectionStability`](../TMO/Reparametrization/ProjectionStability/ProjectionStability.lean) |
| `TMO.ScreeningContinuity` | [`TMO.Reparametrization.ScreeningContinuity`](../TMO/Reparametrization/ScreeningContinuity.lean) |
| `TMO.UnconditionalRate` | [`TMO.Reparametrization.ModerateDeviations.UnconditionalRate`](../TMO/Reparametrization/ModerateDeviations/UnconditionalRate.lean) |

</details>

<details>
<summary>Bias</summary>

| Earlier import | Current import |
|---|---|
| `TMO.BiasAggregation` | [`TMO.Bias.Decomposition.BiasAggregation`](../TMO/Bias/Decomposition/BiasAggregation.lean) |
| `TMO.BiasComponents` | [`TMO.Bias.Decomposition.BiasComponents`](../TMO/Bias/Decomposition/BiasComponents.lean) |
| `TMO.BiasReduction` | [`TMO.Bias.Decomposition.BiasReduction`](../TMO/Bias/Decomposition/BiasReduction.lean) |
| `TMO.CorrectionRegime` | [`TMO.Bias.Residualization.CorrectionRegime`](../TMO/Bias/Residualization/CorrectionRegime.lean) |
| `TMO.ExactBias` | [`TMO.Bias.Decomposition.ExactBias`](../TMO/Bias/Decomposition/ExactBias.lean) |
| `TMO.FeasibleCorrection` | [`TMO.Bias.Residualization.FeasibleCorrection`](../TMO/Bias/Residualization/FeasibleCorrection.lean) |
| `TMO.FeasibleDecomposition` | [`TMO.Bias.Residualization.FeasibleDecomposition`](../TMO/Bias/Residualization/FeasibleDecomposition.lean) |
| `TMO.NullAggregate` | [`TMO.Bias.RarePairs.NullAggregate`](../TMO/Bias/RarePairs/NullAggregate.lean) |
| `TMO.NullMoments` | [`TMO.Bias.RarePairs.NullMoments`](../TMO/Bias/RarePairs/NullMoments.lean) |
| `TMO.NullOutside` | [`TMO.Bias.RarePairs.NullOutside`](../TMO/Bias/RarePairs/NullOutside.lean) |
| `TMO.NullScreening` | [`TMO.Bias.RarePairs.NullScreening`](../TMO/Bias/RarePairs/NullScreening.lean) |
| `TMO.OracleApproximation` | [`TMO.Bias.Oracle.OracleApproximation`](../TMO/Bias/Oracle/OracleApproximation.lean) |
| `TMO.OracleComparison` | [`TMO.Bias.Oracle.OracleComparison`](../TMO/Bias/Oracle/OracleComparison.lean) |
| `TMO.RareReference` | [`TMO.Bias.RarePairs.RareReference`](../TMO/Bias/RarePairs/RareReference.lean) |
| `TMO.ScaleCancellation` | [`TMO.Bias.Residualization.ScaleCancellation`](../TMO/Bias/Residualization/ScaleCancellation.lean) |
| `TMO.ScaleRemainder` | [`TMO.Bias.Residualization.ScaleRemainder`](../TMO/Bias/Residualization/ScaleRemainder.lean) |
| `TMO.ScreeningPerturbation` | [`TMO.Bias.Residualization.ScreeningPerturbation`](../TMO/Bias/Residualization/ScreeningPerturbation.lean) |
| `TMO.SparseSelection` | [`TMO.Bias.Residualization.SparseSelection`](../TMO/Bias/Residualization/SparseSelection.lean) |
| `TMO.StrongSelection` | [`TMO.Bias.Residualization.StrongSelection`](../TMO/Bias/Residualization/StrongSelection.lean) |
| `TMO.WeakSelection` | [`TMO.Bias.Residualization.WeakSelection`](../TMO/Bias/Residualization/WeakSelection.lean) |

</details>

<details>
<summary>Variance</summary>

| Earlier import | Current import |
|---|---|
| `TMO.BlockMarginalBound` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.BlockMarginalBound`](../TMO/Variance/ConditionalVariance/RepeatedIndices/BlockMarginalBound.lean) |
| `TMO.BlockPerturbationMoments` | [`TMO.Variance.ConditionalVariance.Clipping.BlockPerturbationMoments`](../TMO/Variance/ConditionalVariance/Clipping/BlockPerturbationMoments.lean) |
| `TMO.CenteredContribution` | [`TMO.Variance.ConditionalVariance.CenteredContribution`](../TMO/Variance/ConditionalVariance/CenteredContribution.lean) |
| `TMO.CenteredSelectionComparison` | [`TMO.Variance.ConditionalVariance.CenteredSelectionComparison`](../TMO/Variance/ConditionalVariance/CenteredSelectionComparison.lean) |
| `TMO.ClippedComparison` | [`TMO.Variance.ConditionalVariance.Clipping.ClippedComparison`](../TMO/Variance/ConditionalVariance/Clipping/ClippedComparison.lean) |
| `TMO.ClippedCovariance` | [`TMO.Variance.ConditionalVariance.Clipping.ClippedCovariance`](../TMO/Variance/ConditionalVariance/Clipping/ClippedCovariance.lean) |
| `TMO.ClippingBound` | [`TMO.Variance.ConditionalVariance.Clipping.ClippingBound`](../TMO/Variance/ConditionalVariance/Clipping/ClippingBound.lean) |
| `TMO.ConditionalMeanBound` | [`TMO.Variance.ConditionalMean.ConditionalMeanBound`](../TMO/Variance/ConditionalMean/ConditionalMeanBound.lean) |
| `TMO.ConditionalMeanMoments` | [`TMO.Variance.ConditionalMean.ConditionalMeanMoments`](../TMO/Variance/ConditionalMean/ConditionalMeanMoments.lean) |
| `TMO.ConditionalMeanTerms` | [`TMO.Variance.ConditionalMean.ConditionalMeanTerms`](../TMO/Variance/ConditionalMean/ConditionalMeanTerms.lean) |
| `TMO.ConditionalProducts` | [`TMO.Variance.ConditionalMean.ConditionalProducts`](../TMO/Variance/ConditionalMean/ConditionalProducts.lean) |
| `TMO.ConditionalSelectionCovariance` | [`TMO.Variance.ConditionalVariance.ConditionalSelectionCovariance`](../TMO/Variance/ConditionalVariance/ConditionalSelectionCovariance.lean) |
| `TMO.ConditionalVarianceBound` | [`TMO.Variance.ConditionalVariance.ConditionalVarianceBound`](../TMO/Variance/ConditionalVariance/ConditionalVarianceBound.lean) |
| `TMO.ConditionalVarianceExpansion` | [`TMO.Variance.ConditionalVariance.ConditionalVarianceExpansion`](../TMO/Variance/ConditionalVariance/ConditionalVarianceExpansion.lean) |
| `TMO.ConditionalVarianceRate` | [`TMO.Variance.ConditionalVariance.ConditionalVarianceRate`](../TMO/Variance/ConditionalVariance/ConditionalVarianceRate.lean) |
| `TMO.CovarianceClasses` | [`TMO.Variance.ConditionalVariance.CovarianceClasses`](../TMO/Variance/ConditionalVariance/CovarianceClasses.lean) |
| `TMO.DiagonalAggregate` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalAggregate`](../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalAggregate.lean) |
| `TMO.DiagonalChange` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalChange`](../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalChange.lean) |
| `TMO.DiagonalMass` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalMass`](../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalMass.lean) |
| `TMO.DiagonalRate` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalRate`](../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalRate.lean) |
| `TMO.DiagonalSelection` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalSelection`](../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalSelection.lean) |
| `TMO.DiagonalTerm` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalTerm`](../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/DiagonalTerm.lean) |
| `TMO.EqualPairContribution` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.EqualPairContribution`](../TMO/Variance/ConditionalVariance/RepeatedIndices/EqualPairContribution.lean) |
| `TMO.FourLinear` | [`TMO.Variance.ConditionalVariance.NullPairs.FourLinear`](../TMO/Variance/ConditionalVariance/NullPairs/FourLinear.lean) |
| `TMO.FourLinearBound` | [`TMO.Variance.ConditionalVariance.NullPairs.FourLinearBound`](../TMO/Variance/ConditionalVariance/NullPairs/FourLinearBound.lean) |
| `TMO.FourLinearRate` | [`TMO.Variance.ConditionalVariance.NullPairs.FourLinearRate`](../TMO/Variance/ConditionalVariance/NullPairs/FourLinearRate.lean) |
| `TMO.FourRowBlock` | [`TMO.Variance.ConditionalVariance.SupportedPairs.FourRowBlock`](../TMO/Variance/ConditionalVariance/SupportedPairs/FourRowBlock.lean) |
| `TMO.FourRowBounds` | [`TMO.Variance.ConditionalVariance.SupportedPairs.FourRowBounds`](../TMO/Variance/ConditionalVariance/SupportedPairs/FourRowBounds.lean) |
| `TMO.FourRowChange` | [`TMO.Variance.ConditionalVariance.SupportedPairs.FourRowChange`](../TMO/Variance/ConditionalVariance/SupportedPairs/FourRowChange.lean) |
| `TMO.FourRowMoments` | [`TMO.Variance.ConditionalVariance.SupportedPairs.FourRowMoments`](../TMO/Variance/ConditionalVariance/SupportedPairs/FourRowMoments.lean) |
| `TMO.MeanNullBound` | [`TMO.Variance.ConditionalMean.MeanNullBound`](../TMO/Variance/ConditionalMean/MeanNullBound.lean) |
| `TMO.MeanNullComparison` | [`TMO.Variance.ConditionalMean.MeanNullComparison`](../TMO/Variance/ConditionalMean/MeanNullComparison.lean) |
| `TMO.MeanScaleCancellation` | [`TMO.Variance.ConditionalMean.MeanScaleCancellation`](../TMO/Variance/ConditionalMean/MeanScaleCancellation.lean) |
| `TMO.MeanScaleExpansion` | [`TMO.Variance.ConditionalMean.MeanScaleExpansion`](../TMO/Variance/ConditionalMean/MeanScaleExpansion.lean) |
| `TMO.MeanSupportBound` | [`TMO.Variance.ConditionalMean.MeanSupportBound`](../TMO/Variance/ConditionalMean/MeanSupportBound.lean) |
| `TMO.MeanSupportComparison` | [`TMO.Variance.ConditionalMean.MeanSupportComparison`](../TMO/Variance/ConditionalMean/MeanSupportComparison.lean) |
| `TMO.NullCrossRate` | [`TMO.Variance.ConditionalVariance.NullPairs.NullCrossRate`](../TMO/Variance/ConditionalVariance/NullPairs/NullCrossRate.lean) |
| `TMO.NullEndpoint` | [`TMO.Variance.ConditionalVariance.NullPairs.NullEndpoint`](../TMO/Variance/ConditionalVariance/NullPairs/NullEndpoint.lean) |
| `TMO.NullEndpointMoments` | [`TMO.Variance.ConditionalVariance.NullPairs.NullEndpointMoments`](../TMO/Variance/ConditionalVariance/NullPairs/NullEndpointMoments.lean) |
| `TMO.NullFourBlock` | [`TMO.Variance.ConditionalVariance.NullPairs.NullFourBlock`](../TMO/Variance/ConditionalVariance/NullPairs/NullFourBlock.lean) |
| `TMO.NullInteraction` | [`TMO.Variance.ConditionalVariance.NullPairs.NullInteraction`](../TMO/Variance/ConditionalVariance/NullPairs/NullInteraction.lean) |
| `TMO.NullInteractionMoments` | [`TMO.Variance.ConditionalVariance.NullPairs.NullInteractionMoments`](../TMO/Variance/ConditionalVariance/NullPairs/NullInteractionMoments.lean) |
| `TMO.NullMarginRemainder` | [`TMO.Variance.ConditionalVariance.NullPairs.NullMarginRemainder`](../TMO/Variance/ConditionalVariance/NullPairs/NullMarginRemainder.lean) |
| `TMO.NullPairGeometry` | [`TMO.Variance.ConditionalVariance.NullPairs.NullPairGeometry`](../TMO/Variance/ConditionalVariance/NullPairs/NullPairGeometry.lean) |
| `TMO.NullWeightSums` | [`TMO.Variance.ConditionalVariance.NullPairs.NullWeightSums`](../TMO/Variance/ConditionalVariance/NullPairs/NullWeightSums.lean) |
| `TMO.PairSymmetries` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.PairSymmetries`](../TMO/Variance/ConditionalVariance/RepeatedIndices/PairSymmetries.lean) |
| `TMO.PopulationScreening` | [`TMO.Variance.PopulationOracle.PopulationScreening`](../TMO/Variance/PopulationOracle/PopulationScreening.lean) |
| `TMO.PopulationSupport` | [`TMO.Variance.PopulationOracle.PopulationSupport`](../TMO/Variance/PopulationOracle/PopulationSupport.lean) |
| `TMO.PopulationVariance` | [`TMO.Variance.PopulationOracle.PopulationVariance`](../TMO/Variance/PopulationOracle/PopulationVariance.lean) |
| `TMO.RepeatedContribution` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.RepeatedContribution`](../TMO/Variance/ConditionalVariance/RepeatedIndices/RepeatedContribution.lean) |
| `TMO.SelectionCovariance` | [`TMO.Variance.ConditionalVariance.SelectionCovariance`](../TMO/Variance/ConditionalVariance/SelectionCovariance.lean) |
| `TMO.SupportedCrossRate` | [`TMO.Variance.ConditionalVariance.SupportedPairs.SupportedCrossRate`](../TMO/Variance/ConditionalVariance/SupportedPairs/SupportedCrossRate.lean) |
| `TMO.SupportedCrossWeight` | [`TMO.Variance.ConditionalVariance.SupportedPairs.SupportedCrossWeight`](../TMO/Variance/ConditionalVariance/SupportedPairs/SupportedCrossWeight.lean) |
| `TMO.ThreeRowBlock` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.ThreeRowBlock`](../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/ThreeRowBlock.lean) |
| `TMO.TripleAggregate` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.TripleAggregate`](../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/TripleAggregate.lean) |
| `TMO.TripleLinear` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.TripleLinear`](../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/TripleLinear.lean) |
| `TMO.TripleRate` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.TripleRate`](../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/TripleRate.lean) |
| `TMO.TripleRemainder` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.TripleRemainder`](../TMO/Variance/ConditionalVariance/RepeatedIndices/ThreeRows/TripleRemainder.lean) |
| `TMO.VarianceNormalization` | [`TMO.Variance.VarianceNormalization`](../TMO/Variance/VarianceNormalization.lean) |
| `TMO.VarianceReduction` | [`TMO.Variance.VarianceReduction`](../TMO/Variance/VarianceReduction.lean) |
| `TMO.WeightedBlockSquares` | [`TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.WeightedBlockSquares`](../TMO/Variance/ConditionalVariance/RepeatedIndices/Diagonal/WeightedBlockSquares.lean) |

</details>

<details>
<summary>Minimax</summary>

| Earlier import | Current import |
|---|---|
| `TMO.MatchingLower` | [`TMO.Minimax.LowerBound.MatchingLower`](../TMO/Minimax/LowerBound/MatchingLower.lean) |
| `TMO.MatchingModel` | [`TMO.Minimax.LowerBound.MatchingModel`](../TMO/Minimax/LowerBound/MatchingModel.lean) |
| `TMO.MinimaxAggregation` | [`TMO.Minimax.UpperBound.MinimaxAggregation`](../TMO/Minimax/UpperBound/MinimaxAggregation.lean) |
| `TMO.MinimaxEndpoint` | [`TMO.Minimax.UpperBound.MinimaxEndpoint`](../TMO/Minimax/UpperBound/MinimaxEndpoint.lean) |
| `TMO.MinimaxEnvelope` | [`TMO.Minimax.UpperBound.MinimaxEnvelope`](../TMO/Minimax/UpperBound/MinimaxEnvelope.lean) |
| `TMO.MinimaxLower` | [`TMO.Minimax.LowerBound.MinimaxLower`](../TMO/Minimax/LowerBound/MinimaxLower.lean) |
| `TMO.MinimaxMiss` | [`TMO.Minimax.UpperBound.MinimaxMiss`](../TMO/Minimax/UpperBound/MinimaxMiss.lean) |
| `TMO.MinimaxRates` | [`TMO.Minimax.MinimaxRates`](../TMO/Minimax/MinimaxRates.lean) |
| `TMO.MinimaxRisk` | [`TMO.Minimax.MinimaxRisk`](../TMO/Minimax/MinimaxRisk.lean) |
| `TMO.MinimaxScale` | [`TMO.Minimax.UpperBound.MinimaxScale`](../TMO/Minimax/UpperBound/MinimaxScale.lean) |

</details>

<details>
<summary>Regret</summary>

| Earlier import | Current import |
|---|---|
| `TMO.AnchorCost` | [`TMO.Regret.SelectionComparison.AnchorCost`](../TMO/Regret/SelectionComparison/AnchorCost.lean) |
| `TMO.AnchorCounts` | [`TMO.Regret.SelectionComparison.AnchorCounts`](../TMO/Regret/SelectionComparison/AnchorCounts.lean) |
| `TMO.AnchorCrossing` | [`TMO.Regret.SelectionComparison.AnchorCrossing`](../TMO/Regret/SelectionComparison/AnchorCrossing.lean) |
| `TMO.AnchorEnergy` | [`TMO.Regret.SelectionComparison.AnchorEnergy`](../TMO/Regret/SelectionComparison/AnchorEnergy.lean) |
| `TMO.AnchorIndependence` | [`TMO.Regret.OracleBank.AnchorIndependence`](../TMO/Regret/OracleBank/AnchorIndependence.lean) |
| `TMO.AnchorMoments` | [`TMO.Regret.OracleBank.AnchorMoments`](../TMO/Regret/OracleBank/AnchorMoments.lean) |
| `TMO.AnchorSelection` | [`TMO.Regret.SelectionComparison.AnchorSelection`](../TMO/Regret/SelectionComparison/AnchorSelection.lean) |
| `TMO.BankApproximation` | [`TMO.Regret.OracleBank.BankApproximation`](../TMO/Regret/OracleBank/BankApproximation.lean) |
| `TMO.BankBlocks` | [`TMO.Regret.OracleBank.BankBlocks`](../TMO/Regret/OracleBank/BankBlocks.lean) |
| `TMO.BankBounds` | [`TMO.Regret.Calibration.BankBounds`](../TMO/Regret/Calibration/BankBounds.lean) |
| `TMO.BankCalibration` | [`TMO.Regret.Calibration.BankCalibration`](../TMO/Regret/Calibration/BankCalibration.lean) |
| `TMO.BankContrast` | [`TMO.Regret.OracleBank.BankContrast`](../TMO/Regret/OracleBank/BankContrast.lean) |
| `TMO.BankLevels` | [`TMO.Regret.Calibration.BankLevels`](../TMO/Regret/Calibration/BankLevels.lean) |
| `TMO.BankMoments` | [`TMO.Regret.OracleBank.BankMoments`](../TMO/Regret/OracleBank/BankMoments.lean) |
| `TMO.BankOracle` | [`TMO.Regret.OracleBank.BankOracle`](../TMO/Regret/OracleBank/BankOracle.lean) |
| `TMO.BankRateBounds` | [`TMO.Regret.OracleBank.BankRateBounds`](../TMO/Regret/OracleBank/BankRateBounds.lean) |
| `TMO.BankRegime` | [`TMO.Regret.OracleBank.BankRegime`](../TMO/Regret/OracleBank/BankRegime.lean) |
| `TMO.BankScaleLower` | [`TMO.Regret.Calibration.BankScaleLower`](../TMO/Regret/Calibration/BankScaleLower.lean) |
| `TMO.BankTrace` | [`TMO.Regret.SelectionComparison.BankTrace`](../TMO/Regret/SelectionComparison/BankTrace.lean) |
| `TMO.BlockScreen` | [`TMO.Regret.OracleBank.BlockScreen`](../TMO/Regret/OracleBank/BlockScreen.lean) |
| `TMO.ContrastProbability` | [`TMO.Regret.OracleBank.ContrastProbability`](../TMO/Regret/OracleBank/ContrastProbability.lean) |
| `TMO.CoupledScreen` | [`TMO.Regret.FeasibleTransfer.CoupledScreen`](../TMO/Regret/FeasibleTransfer/CoupledScreen.lean) |
| `TMO.CrossingWidth` | [`TMO.Regret.SelectionComparison.CrossingWidth`](../TMO/Regret/SelectionComparison/CrossingWidth.lean) |
| `TMO.GridBias` | [`TMO.Regret.Grid.GridBias`](../TMO/Regret/Grid/GridBias.lean) |
| `TMO.OutcomeOrder` | [`TMO.Regret.Selector.OutcomeOrder`](../TMO/Regret/Selector/OutcomeOrder.lean) |
| `TMO.RegretGrid` | [`TMO.Regret.Grid.RegretGrid`](../TMO/Regret/Grid/RegretGrid.lean) |
| `TMO.RegretRates` | [`TMO.Regret.Grid.RegretRates`](../TMO/Regret/Grid/RegretRates.lean) |
| `TMO.RegretReduction` | [`TMO.Regret.Calibration.RegretReduction`](../TMO/Regret/Calibration/RegretReduction.lean) |
| `TMO.ResidualNonzero` | [`TMO.Regret.Selector.ResidualNonzero`](../TMO/Regret/Selector/ResidualNonzero.lean) |
| `TMO.SampleSeparation` | [`TMO.Regret.Selector.SampleSeparation`](../TMO/Regret/Selector/SampleSeparation.lean) |
| `TMO.ScaleProbability` | [`TMO.Regret.Calibration.ScaleProbability`](../TMO/Regret/Calibration/ScaleProbability.lean) |
| `TMO.Selector` | [`TMO.Regret.Selector.Selector`](../TMO/Regret/Selector/Selector.lean) |
| `TMO.SharedSelection` | [`TMO.Regret.Calibration.SharedSelection`](../TMO/Regret/Calibration/SharedSelection.lean) |
| `TMO.SignedBias` | [`TMO.Regret.Grid.SignedBias`](../TMO/Regret/Grid/SignedBias.lean) |
| `TMO.TransferBlock` | [`TMO.Regret.FeasibleTransfer.TransferBlock`](../TMO/Regret/FeasibleTransfer/TransferBlock.lean) |
| `TMO.TransferClasses` | [`TMO.Regret.FeasibleTransfer.TransferClasses`](../TMO/Regret/FeasibleTransfer/TransferClasses.lean) |
| `TMO.TransferCoefficient` | [`TMO.Regret.FeasibleTransfer.RepeatedIndices.TransferCoefficient`](../TMO/Regret/FeasibleTransfer/RepeatedIndices/TransferCoefficient.lean) |
| `TMO.TransferContrast` | [`TMO.Regret.FeasibleTransfer.TransferContrast`](../TMO/Regret/FeasibleTransfer/TransferContrast.lean) |
| `TMO.TransferCorrection` | [`TMO.Regret.FeasibleTransfer.ThreeRows.TransferCorrection`](../TMO/Regret/FeasibleTransfer/ThreeRows/TransferCorrection.lean) |
| `TMO.TransferCrossing` | [`TMO.Regret.FeasibleTransfer.RepeatedIndices.TransferCrossing`](../TMO/Regret/FeasibleTransfer/RepeatedIndices/TransferCrossing.lean) |
| `TMO.TransferEndpoint` | [`TMO.Regret.FeasibleTransfer.ThreeRows.TransferEndpoint`](../TMO/Regret/FeasibleTransfer/ThreeRows/TransferEndpoint.lean) |
| `TMO.TransferExpansion` | [`TMO.Regret.FeasibleTransfer.TransferExpansion`](../TMO/Regret/FeasibleTransfer/TransferExpansion.lean) |
| `TMO.TransferFour` | [`TMO.Regret.FeasibleTransfer.FourRows.TransferFour`](../TMO/Regret/FeasibleTransfer/FourRows/TransferFour.lean) |
| `TMO.TransferLoad` | [`TMO.Regret.FeasibleTransfer.TransferLoad`](../TMO/Regret/FeasibleTransfer/TransferLoad.lean) |
| `TMO.TransferMean` | [`TMO.Regret.FeasibleTransfer.TransferMean`](../TMO/Regret/FeasibleTransfer/TransferMean.lean) |
| `TMO.TransferProbability` | [`TMO.Regret.FeasibleTransfer.TransferProbability`](../TMO/Regret/FeasibleTransfer/TransferProbability.lean) |
| `TMO.TransferRegime` | [`TMO.Regret.FeasibleTransfer.TransferRegime`](../TMO/Regret/FeasibleTransfer/TransferRegime.lean) |
| `TMO.TransferRepeated` | [`TMO.Regret.FeasibleTransfer.RepeatedIndices.TransferRepeated`](../TMO/Regret/FeasibleTransfer/RepeatedIndices/TransferRepeated.lean) |
| `TMO.TransferThreshold` | [`TMO.Regret.FeasibleTransfer.ThreeRows.TransferThreshold`](../TMO/Regret/FeasibleTransfer/ThreeRows/TransferThreshold.lean) |
| `TMO.TransferTriple` | [`TMO.Regret.FeasibleTransfer.ThreeRows.TransferTriple`](../TMO/Regret/FeasibleTransfer/ThreeRows/TransferTriple.lean) |
| `TMO.TransferTripleCost` | [`TMO.Regret.FeasibleTransfer.ThreeRows.TransferTripleCost`](../TMO/Regret/FeasibleTransfer/ThreeRows/TransferTripleCost.lean) |
| `TMO.TransferTripleSum` | [`TMO.Regret.FeasibleTransfer.ThreeRows.TransferTripleSum`](../TMO/Regret/FeasibleTransfer/ThreeRows/TransferTripleSum.lean) |
| `TMO.TransferVariance` | [`TMO.Regret.FeasibleTransfer.TransferVariance`](../TMO/Regret/FeasibleTransfer/TransferVariance.lean) |

</details>

<details>
<summary>Endpoint</summary>

| Earlier import | Current import |
|---|---|
| `TMO.EndpointDistribution` | [`TMO.Endpoint.EndpointDistribution`](../TMO/Endpoint/EndpointDistribution.lean) |
| `TMO.EndpointProjection` | [`TMO.Endpoint.EndpointProjection`](../TMO/Endpoint/EndpointProjection.lean) |
| `TMO.EndpointQuartiles` | [`TMO.Endpoint.EndpointQuartiles`](../TMO/Endpoint/EndpointQuartiles.lean) |
| `TMO.EndpointScores` | [`TMO.Endpoint.EndpointScores`](../TMO/Endpoint/EndpointScores.lean) |
| `TMO.EndpointTransfer` | [`TMO.Endpoint.EndpointTransfer`](../TMO/Endpoint/EndpointTransfer.lean) |

</details>
