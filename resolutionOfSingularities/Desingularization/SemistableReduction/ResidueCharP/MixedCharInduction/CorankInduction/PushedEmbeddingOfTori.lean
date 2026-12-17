import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPropertyOfJacobian
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianValues
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValueAlgebra
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValue
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open IntermediateField
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem existsPushedEmbedding_of_tori (hT : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => TorusInvariantValuationIsGauss gr.Eb (OfResidueField κ))
    (hQ : ExistsGenericPreEmbedding.{u}) (hF : ExistsPushedFamilies.{u}) : ExistsPushedEmbedding.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH K₀ j T hfin hind hall hvff hfull N a ha n FF htor nA ℓA X he hgrp M hM
  have hK₀ : HasMonomialLocalUniformization (normValuation _) K₀ := by
    have h0 := hall K₀.val
    rwa [IntermediateField.fieldRange_val] at h0
  have hMonomialLocalUniformization : HasMonomialLocalUniformization (normValuation _) (adjoinParams K₀ T) :=
    (hT kk gr κ p hrk hH K₀ j T N a hfin hind ha (fun i => (htor i).elim fun t ht => ⟨FF t, ht⟩)).2 hK₀
  obtain ⟨Y, hY1, hY2, hY3⟩ := hQ kk gr κ p hrk hH (adjoinParams K₀ T) N a n FF nA ℓA X hvff hMonomialLocalUniformization ha he M hM
  obtain ⟨Z, hu, hr, hs, hc⟩ :=
    hF kk gr κ p hrk hH K₀ j T hfin hind hall hvff hfull N a ha n FF htor nA ℓA X he hgrp Y hY1 hY2
  exact ⟨Z, by rw [hu, hr, hs, hc]; exact hY3⟩

theorem ballPointExtends_of_jacobianBound (hJ : JacobianBound.{u}) (hB : BallLemmaAcrossValuations.{u}) : LaterGaussExtensionHasBallProperty.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH K hvff hMonomialLocalUniformization N a ha n FF nA ℓA X Y Z _
  obtain ⟨e, d, τ, ν, hdual, hτ, hν, hτν, hE, hJmem, hJmono⟩ :=
    hJ kk gr κ p hrk hH K hvff hMonomialLocalUniformization N a ha n FF nA ℓA X (MonomialElements.toParameterPoint Y) Z.m Z.b Z.r Z.r_mem Z.gauss Z.Qb Z.Qb_Q
      Z.Qb_b Z.R₁ (fun f hf => ⟨(Z.above f hf).1, (Z.above f hf).2.2⟩) Z.mono.1 Z.mono.2 Z.A₁ Z.hA₁.1
      Z.hA₁.2 Z.den
  exact MonomialElements.hasBallProperty_of_jacobian_det Z (hB kk gr κ p hrk hH K hvff hMonomialLocalUniformization N a ha n FF nA ℓA) e d τ ν hdual hτ hν hτν hE hJmem hJmono

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
