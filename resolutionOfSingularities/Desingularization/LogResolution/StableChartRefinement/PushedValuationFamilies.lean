import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.CompatibleFamilyPushedValuation
import Desingularization.LogResolution.StableChartRefinement.FamilyParamsGaussTuple
import Desingularization.LogResolution.StableChartRefinement.HenselianRestrictedPowerSeries
import Desingularization.LogResolution.StableChartRefinement.ParameterFixingHahnSeries
import Desingularization.LogResolution.StableChartRefinement.TorusActionOfParameterFixing
import Desingularization.LogResolution.StableChartRefinement.TorusForParameter
import Desingularization.LogResolution.HahnFieldEmbeddings.FamilyExtension
import Desingularization.LogResolution.StableChartRefinement.FullOfMonomialization
import Desingularization.LogResolution.StableChartRefinement.CloseMovesAndJacobianBound
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamilyFixingParameter
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormLtOneIdeal
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.ValuationCharts.TrivialValuationDerivations
import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
import Desingularization.LogResolution.StableChartRefinement.GaussNormPreservation
import Desingularization.LogResolution.StableChartRefinement.UniformizabilityAtImage
import Desingularization.LogResolution.StableChartRefinement.GroupLawOfStandingHypotheses
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedFamilies

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem isGaussTuple_append_familyParams (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y) :
    IsGaussTuple (normValuation _) Y.Q.fieldRange.val (Fin.append a Y.c) 1 := by
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := (Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p H.inf).2
  exact isGaussTuple_append_familyParams_fieldRange IsPresentedFunction.exists_tateExpansion Y H.ga

theorem exists_pushedValuationWithFamilies_of_hasGroupLaw (hLH : PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hP1 : ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Y : PushedValuation X)
    (H : StandingHypotheses K₀ T a FF ℓA X Y) (hIso : AutomorphismPreservesGaussNorm Y)
    (hGrp : ∀ t (Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)), FixesParameterAndMatchesPoints Y t Φ₁ → Φ₁.HasGroupLaw)
    (hTh : ∃ Θp, FixesParameterActsByTransition Y Θp) (hτ : ∃ τ, IsTorusForParameter Y τ) (hfull : IsFull (normValuation _) Y.Q.fieldRange) :
    ∃ Z : PushedValuationWithFamilies X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c :=
  exists_pushedValuationWithFamilies_of_isCompatibleFamily Y H.preserves_center_lowers_corank (isGaussTuple_append_familyParams Y H)
    (fun t => (exists_fixesParameterAndMatchesPoints_realHahnSeries hLH hP1 Y H hIso t).elim fun Φ₁ h => ⟨Φ₁, isCompatibleFamily_of_fixesParameterAndMatchesPoints h (hGrp t Φ₁ h)⟩) hTh hτ hfull

theorem exists_isTorusForParameter_of_standingHypotheses (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y) : ∃ τ, IsTorusForParameter Y τ := by
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := (Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p H.inf).2
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact exists_isTorusForParameter (Desingularization.LogResolution.AdditiveWords.familiesExtend k (Desingularization.AbsorbingWords.RealHahnSeries κ)) Y H

theorem hasLocalMonomialization_embedding_fieldRange (hLH : PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hP1 : ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Y : PushedValuation X)
    (H : StandingHypotheses K₀ T a FF ℓA X Y) (hIso : AutomorphismPreservesGaussNorm Y) : HasLocalMonomialization Y.pushedGround (normValuation _) Y.Q.fieldRange := by
  refine ImageGenerators.hasLocalMonomialization_fieldRange_of_isTorusAction Y H (fun i => ?_) (exists_isTorusForParameter_of_standingHypotheses Y H)
  obtain ⟨t, ht⟩ := H.tor i
  obtain ⟨Φ₁, hC⟩ := exists_fixesParameterAndMatchesPoints_realHahnSeries hLH hP1 Y H hIso t
  exact ⟨Φ₁, isTorusAction_of_fixesParameterAndMatchesPoints Y H t i ht Φ₁ hC⟩

theorem isFull_embedding_fieldRange (hLH : PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hP1 : ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Y : PushedValuation X)
    (H : StandingHypotheses K₀ T a FF ℓA X Y) (hIso : AutomorphismPreservesGaussNorm Y) : IsFull (normValuation _) Y.Q.fieldRange :=
  ImageGenerators.isFull_fieldRange_of_hasLocalMonomialization PushedValuation.pushedJacobianBound Y H (hasLocalMonomialization_embedding_fieldRange hLH hP1 Y H hIso)

theorem exists_pushedValuationWithFamilies_of_thetaPush (hN1 : ThetaPushNearPointHahn.{u}) (hN2 : ThetaPushAdditiveHahn.{u}) (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y) (hIso : AutomorphismPreservesGaussNorm Y)
    (hGrp : ∀ t (Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)), FixesParameterAndMatchesPoints Y t Φ₁ → Φ₁.HasGroupLaw) :
    ∃ Z : PushedValuationWithFamilies X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c := by
  obtain ⟨hBig, hC⟩ := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p H.inf
  have := hC
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc => by
    rw [NormedField.valuation_apply]; ext; simpa using hBig.triv c hc
  have hLH : PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ) := pointsExtendToHenselization hw
  have hP1 : ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ) := existsProductChart hw
  exact exists_pushedValuationWithFamilies_of_hasGroupLaw hLH hP1 Y H hIso hGrp (exists_automorphismFamily_fixesParameterActsByTransition hN1 hN2 Y H) (exists_isTorusForParameter_of_standingHypotheses Y H) (isFull_embedding_fieldRange hLH hP1 Y H hIso)

end

theorem uniformizableAtImageAmbient : UniformNearness.UniformizableAtImageAmbient.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk κg K₀ j T N n nA a FF ℓA X Y H
  obtain ⟨hBig, hC⟩ := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk
  have := hC
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc => by
    rw [NormedField.valuation_apply]; ext; simpa using hBig.triv c hc
  exact hasLocalMonomialization_embedding_fieldRange (pointsExtendToHenselization hw) (existsProductChart hw) Y H (automorphismPreservesGaussNorm_of_standingHypotheses Y H)

theorem existsPushedFamilies_of_thetaPushAdditiveHahn (hN2 : ThetaPushAdditiveHahn.{u}) : ExistsPushedFamilies.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf κg K₀ j T hess hai hUnitMonomialForm hvff hfull N a ha n FF htor nA ℓA X he hcap Y hYF hYM
  have H : StandingHypotheses K₀ T a FF ℓA X Y := ⟨hinf, hess, hai, hUnitMonomialForm, hvff, hfull, ha, htor, he, hcap, hYF, hYM⟩
  exact exists_pushedValuationWithFamilies_of_thetaPush (UniformNearness.thetaPushNearPointHahn_of_uniformizableAtImageAmbient uniformizableAtImageAmbient) hN2 Y H (automorphismPreservesGaussNorm_of_standingHypotheses Y H)
    (hasGroupLaw_of_standingHypotheses Y H (uniformizableAtImageAmbient k κ p hinf κg K₀ j T N n nA a FF ℓA X Y H))

end PushedFamilies
end Desingularization.LogResolution.PushedBall
