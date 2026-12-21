/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

/- Main results and supporting proofs

The seven imports below are the main statements. The remaining groups
expose the supporting mathematics in the order of the manuscript.
-/

public import TMO.Reparametrization
public import TMO.BiasApproximation
public import TMO.StandardDeviationBound
public import TMO.RiskApproximation
public import TMO.MinimaxOptimality
public import TMO.ConsistentRegretMinimization
public import TMO.EndpointEstimationConsistency

-- Model
public import TMO.Model.Asymptotics
public import TMO.Model.BiasRates
public import TMO.Model.Estimator
public import TMO.Model.Model
public import TMO.Model.Moments
public import TMO.Model.Risk
public import TMO.Model.Thresholds

-- Shared
public import TMO.Shared.Covariance.AuxiliaryScales
public import TMO.Shared.Covariance.BlockScale
public import TMO.Shared.Covariance.CenteredBounds
public import TMO.Shared.Covariance.OracleParameters
public import TMO.Shared.Covariance.OracleScales
public import TMO.Shared.GaussianRepresentation.Oracle
public import TMO.Shared.GaussianRepresentation.OracleRotation
public import TMO.Shared.GaussianRepresentation.OracleScreen
public import TMO.Shared.GaussianRepresentation.PopulationOracle
public import TMO.Shared.Projection.Projection
public import TMO.Shared.Projection.ProjectionMoments
public import TMO.Shared.Projection.WeightedProjection
public import TMO.Shared.Screening.ConditionalSelection
public import TMO.Shared.Screening.ScreeningLaw

-- Reparametrization
public import TMO.Reparametrization.ModerateDeviations.ConditionalRate
public import TMO.Reparametrization.ModerateDeviations.ConditionalScreening
public import TMO.Reparametrization.ModerateDeviations.Inversion
public import TMO.Reparametrization.ModerateDeviations.UnconditionalRate
public import TMO.Reparametrization.ProjectionStability.NullProjection
public import TMO.Reparametrization.ProjectionStability.PrimaryEvent
public import TMO.Reparametrization.ProjectionStability.PrimaryPerturbation
public import TMO.Reparametrization.ProjectionStability.PrimaryTails
public import TMO.Reparametrization.ProjectionStability.ProjectionEvent
public import TMO.Reparametrization.ProjectionStability.ProjectionStability
public import TMO.Reparametrization.ScreeningContinuity

-- Bias
public import TMO.Bias.Decomposition.BiasAggregation
public import TMO.Bias.Decomposition.BiasComponents
public import TMO.Bias.Decomposition.BiasReduction
public import TMO.Bias.Decomposition.ExactBias
public import TMO.Bias.Oracle.OracleApproximation
public import TMO.Bias.Oracle.OracleComparison
public import TMO.Bias.RarePairs.NullAggregate
public import TMO.Bias.RarePairs.NullMoments
public import TMO.Bias.RarePairs.NullOutside
public import TMO.Bias.RarePairs.NullScreening
public import TMO.Bias.RarePairs.RareReference
public import TMO.Bias.Residualization.CorrectionRegime
public import TMO.Bias.Residualization.FeasibleCorrection
public import TMO.Bias.Residualization.FeasibleDecomposition
public import TMO.Bias.Residualization.ScaleCancellation
public import TMO.Bias.Residualization.ScaleRemainder
public import TMO.Bias.Residualization.ScreeningPerturbation
public import TMO.Bias.Residualization.SparseSelection
public import TMO.Bias.Residualization.StrongSelection
public import TMO.Bias.Residualization.WeakSelection

-- Variance
public import TMO.Variance.ConditionalMean.ConditionalMeanBound
public import TMO.Variance.ConditionalMean.ConditionalMeanMoments
public import TMO.Variance.ConditionalMean.ConditionalMeanTerms
public import TMO.Variance.ConditionalMean.ConditionalProducts
public import TMO.Variance.ConditionalMean.MeanNullBound
public import TMO.Variance.ConditionalMean.MeanNullComparison
public import TMO.Variance.ConditionalMean.MeanScaleCancellation
public import TMO.Variance.ConditionalMean.MeanScaleExpansion
public import TMO.Variance.ConditionalMean.MeanSupportBound
public import TMO.Variance.ConditionalMean.MeanSupportComparison
public import TMO.Variance.ConditionalVariance.CenteredContribution
public import TMO.Variance.ConditionalVariance.CenteredSelectionComparison
public import TMO.Variance.ConditionalVariance.Clipping.BlockPerturbationMoments
public import TMO.Variance.ConditionalVariance.Clipping.ClippedComparison
public import TMO.Variance.ConditionalVariance.Clipping.ClippedCovariance
public import TMO.Variance.ConditionalVariance.Clipping.ClippingBound
public import TMO.Variance.ConditionalVariance.ConditionalSelectionCovariance
public import TMO.Variance.ConditionalVariance.ConditionalVarianceBound
public import TMO.Variance.ConditionalVariance.ConditionalVarianceExpansion
public import TMO.Variance.ConditionalVariance.ConditionalVarianceRate
public import TMO.Variance.ConditionalVariance.CovarianceClasses
public import TMO.Variance.ConditionalVariance.NullPairs.FourLinear
public import TMO.Variance.ConditionalVariance.NullPairs.FourLinearBound
public import TMO.Variance.ConditionalVariance.NullPairs.FourLinearRate
public import TMO.Variance.ConditionalVariance.NullPairs.NullCrossRate
public import TMO.Variance.ConditionalVariance.NullPairs.NullEndpoint
public import TMO.Variance.ConditionalVariance.NullPairs.NullEndpointMoments
public import TMO.Variance.ConditionalVariance.NullPairs.NullFourBlock
public import TMO.Variance.ConditionalVariance.NullPairs.NullInteraction
public import TMO.Variance.ConditionalVariance.NullPairs.NullInteractionMoments
public import TMO.Variance.ConditionalVariance.NullPairs.NullMarginRemainder
public import TMO.Variance.ConditionalVariance.NullPairs.NullPairGeometry
public import TMO.Variance.ConditionalVariance.NullPairs.NullWeightSums
public import TMO.Variance.ConditionalVariance.RepeatedIndices.BlockMarginalBound
public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalAggregate
public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalChange
public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalMass
public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalRate
public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalSelection
public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.DiagonalTerm
public import TMO.Variance.ConditionalVariance.RepeatedIndices.Diagonal.WeightedBlockSquares
public import TMO.Variance.ConditionalVariance.RepeatedIndices.EqualPairContribution
public import TMO.Variance.ConditionalVariance.RepeatedIndices.PairSymmetries
public import TMO.Variance.ConditionalVariance.RepeatedIndices.RepeatedContribution
public import TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.ThreeRowBlock
public import TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.TripleAggregate
public import TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.TripleLinear
public import TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.TripleRate
public import TMO.Variance.ConditionalVariance.RepeatedIndices.ThreeRows.TripleRemainder
public import TMO.Variance.ConditionalVariance.SelectionCovariance
public import TMO.Variance.ConditionalVariance.SupportedPairs.FourRowBlock
public import TMO.Variance.ConditionalVariance.SupportedPairs.FourRowBounds
public import TMO.Variance.ConditionalVariance.SupportedPairs.FourRowChange
public import TMO.Variance.ConditionalVariance.SupportedPairs.FourRowMoments
public import TMO.Variance.ConditionalVariance.SupportedPairs.SupportedCrossRate
public import TMO.Variance.ConditionalVariance.SupportedPairs.SupportedCrossWeight
public import TMO.Variance.PopulationOracle.PopulationScreening
public import TMO.Variance.PopulationOracle.PopulationSupport
public import TMO.Variance.PopulationOracle.PopulationVariance
public import TMO.Variance.VarianceNormalization
public import TMO.Variance.VarianceReduction

-- Minimax
public import TMO.Minimax.LowerBound.MatchingLower
public import TMO.Minimax.LowerBound.MatchingModel
public import TMO.Minimax.LowerBound.MinimaxLower
public import TMO.Minimax.MinimaxRates
public import TMO.Minimax.MinimaxRisk
public import TMO.Minimax.UpperBound.MinimaxAggregation
public import TMO.Minimax.UpperBound.MinimaxEndpoint
public import TMO.Minimax.UpperBound.MinimaxEnvelope
public import TMO.Minimax.UpperBound.MinimaxMiss
public import TMO.Minimax.UpperBound.MinimaxScale

-- Regret
public import TMO.Regret.Calibration.BankBounds
public import TMO.Regret.Calibration.BankCalibration
public import TMO.Regret.Calibration.BankLevels
public import TMO.Regret.Calibration.BankScaleLower
public import TMO.Regret.Calibration.RegretReduction
public import TMO.Regret.Calibration.ScaleProbability
public import TMO.Regret.Calibration.SharedSelection
public import TMO.Regret.FeasibleTransfer.CoupledScreen
public import TMO.Regret.FeasibleTransfer.FourRows.TransferFour
public import TMO.Regret.FeasibleTransfer.RepeatedIndices.TransferCoefficient
public import TMO.Regret.FeasibleTransfer.RepeatedIndices.TransferCrossing
public import TMO.Regret.FeasibleTransfer.RepeatedIndices.TransferRepeated
public import TMO.Regret.FeasibleTransfer.ThreeRows.TransferCorrection
public import TMO.Regret.FeasibleTransfer.ThreeRows.TransferEndpoint
public import TMO.Regret.FeasibleTransfer.ThreeRows.TransferThreshold
public import TMO.Regret.FeasibleTransfer.ThreeRows.TransferTriple
public import TMO.Regret.FeasibleTransfer.ThreeRows.TransferTripleCost
public import TMO.Regret.FeasibleTransfer.ThreeRows.TransferTripleSum
public import TMO.Regret.FeasibleTransfer.TransferBlock
public import TMO.Regret.FeasibleTransfer.TransferClasses
public import TMO.Regret.FeasibleTransfer.TransferContrast
public import TMO.Regret.FeasibleTransfer.TransferExpansion
public import TMO.Regret.FeasibleTransfer.TransferLoad
public import TMO.Regret.FeasibleTransfer.TransferMean
public import TMO.Regret.FeasibleTransfer.TransferProbability
public import TMO.Regret.FeasibleTransfer.TransferRegime
public import TMO.Regret.FeasibleTransfer.TransferVariance
public import TMO.Regret.Grid.GridBias
public import TMO.Regret.Grid.RegretGrid
public import TMO.Regret.Grid.RegretRates
public import TMO.Regret.Grid.SignedBias
public import TMO.Regret.OracleBank.AnchorIndependence
public import TMO.Regret.OracleBank.AnchorMoments
public import TMO.Regret.OracleBank.BankApproximation
public import TMO.Regret.OracleBank.BankBlocks
public import TMO.Regret.OracleBank.BankContrast
public import TMO.Regret.OracleBank.BankMoments
public import TMO.Regret.OracleBank.BankOracle
public import TMO.Regret.OracleBank.BankRateBounds
public import TMO.Regret.OracleBank.BankRegime
public import TMO.Regret.OracleBank.BlockScreen
public import TMO.Regret.OracleBank.ContrastProbability
public import TMO.Regret.SelectionComparison.AnchorCost
public import TMO.Regret.SelectionComparison.AnchorCounts
public import TMO.Regret.SelectionComparison.AnchorCrossing
public import TMO.Regret.SelectionComparison.AnchorEnergy
public import TMO.Regret.SelectionComparison.AnchorSelection
public import TMO.Regret.SelectionComparison.BankTrace
public import TMO.Regret.SelectionComparison.CrossingWidth
public import TMO.Regret.Selector.OutcomeOrder
public import TMO.Regret.Selector.ResidualNonzero
public import TMO.Regret.Selector.SampleSeparation
public import TMO.Regret.Selector.Selector

-- Endpoint
public import TMO.Endpoint.EndpointDistribution
public import TMO.Endpoint.EndpointProjection
public import TMO.Endpoint.EndpointQuartiles
public import TMO.Endpoint.EndpointScores
public import TMO.Endpoint.EndpointTransfer
