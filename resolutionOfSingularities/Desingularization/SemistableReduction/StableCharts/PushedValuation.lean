import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.PushedValuationOfCompatibleGroupFamily
import Desingularization.SemistableReduction.StableCharts.ExtraVariablesGaussTuple
import Desingularization.SemistableReduction.StableCharts.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.StableCharts.CompatibleFamilyHahnSeries
import Desingularization.SemistableReduction.StableCharts.TorusExtension
import Desingularization.SemistableReduction.StableCharts.IsometricFamilyTorus
import Desingularization.SemistableReduction.EquivariantFamilies.FamilyGaussExtension
import Desingularization.SemistableReduction.StableCharts.FullValuationJacobianBound
import Desingularization.SemistableReduction.StableCharts.BallLiftingGaussExtension
import Desingularization.SemistableReduction.StableCharts.TransportFamilyExistence
import Desingularization.SemistableReduction.StableCharts.HenselizationPointExtension
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
import Desingularization.SemistableReduction.StableCharts.IsometricOnAdjoin
import Desingularization.SemistableReduction.StableCharts.ShiftedPointInHahnField
import Desingularization.SemistableReduction.StableCharts.GroupLawOfCompatibleFamily
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ProductChartPushforward

section
variable {k κ : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA}

theorem isGaussTuple_append_extraVariables (Y : PushedEmbedding X) (H : StandingHypotheses K₀ T a FF ℓA X Y) :
    IsGaussTuple (normValuation _) Y.Q.fieldRange.val (Fin.append a Y.c) 1 := by
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := (Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p H.inf).2
  exact isGaussTuple_append_extraVariables_fieldRange henselianFunctionsAreRestrictedPowerSeries Y H.ga

theorem exists_pushedValuation_of_isFullValuation (hLH : PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hP1 : ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Y : PushedEmbedding X)
    (H : StandingHypotheses K₀ T a FF ℓA X Y) (hIso : IsIsometricOnAdjoin Y)
    (hGrp : ∀ t (Φ₁ : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c)), IsCompatibleFamily Y t Φ₁ → Φ₁.IsGroupLaw)
    (hTh : ∃ Θp, IsTransportFamily Y Θp) (hτ : ∃ τ, IsTorusOfUnit Y τ) (hfull : IsFullValuation (normValuation _) Y.Q.fieldRange) :
    ∃ Z : PushedValuation X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c :=
  exists_pushedValuation_of_isCompatibleGroupFamily Y H.preserves_center_lowers_corank (isGaussTuple_append_extraVariables Y H)
    (fun t => (exists_isCompatibleFamily_realHahnSeries hLH hP1 Y H hIso t).elim fun Φ₁ h => ⟨Φ₁, isCompatibleGroupFamily_of_isCompatibleFamily h (hGrp t Φ₁ h)⟩) hTh hτ hfull

theorem exists_isTorusOfUnit_of_standingHypotheses (Y : PushedEmbedding X) (H : StandingHypotheses K₀ T a FF ℓA X Y) : ∃ τ, IsTorusOfUnit Y τ := by
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := (Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p H.inf).2
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact exists_isTorusOfUnit (Desingularization.SemistableReduction.EquivariantActions.familiesExtendToGaussExtensions k (Desingularization.AbsorbingWords.RealHahnSeries κ)) Y H

theorem hasLocalMonomialization_fieldRange (hLH : PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hP1 : ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Y : PushedEmbedding X)
    (H : StandingHypotheses K₀ T a FF ℓA X Y) (hIso : IsIsometricOnAdjoin Y) : HasLocalMonomialization (normValuation _) Y.Q.fieldRange := by
  refine EmbeddingFieldRange.hasLocalMonomialization_fieldRange_embedding Y H (fun i => ?_) (exists_isTorusOfUnit_of_standingHypotheses Y H)
  obtain ⟨t, ht⟩ := H.tor i
  obtain ⟨Φ₁, hC⟩ := exists_isCompatibleFamily_realHahnSeries hLH hP1 Y H hIso t
  exact ⟨Φ₁, isTorus_and_toAlgEquiv_parameter_of_isCompatibleFamily Y H t i ht Φ₁ hC⟩

theorem isFullValuation_fieldRange (hLH : PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hP1 : ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Y : PushedEmbedding X)
    (H : StandingHypotheses K₀ T a FF ℓA X Y) (hIso : IsIsometricOnAdjoin Y) : IsFullValuation (normValuation _) Y.Q.fieldRange :=
  EmbeddingFieldRange.isFullValuation_fieldRange_of_jacobianBound PushedValuationExistence.jacobianBound Y H (hasLocalMonomialization_fieldRange hLH hP1 Y H hIso)

theorem exists_pushedValuation_of_isGroupLaw (hN1 : ThetaPushNearShiftedPointInHahnField.{u}) (hN2 : ThetaPushAdditiveInHahnField.{u}) (Y : PushedEmbedding X) (H : StandingHypotheses K₀ T a FF ℓA X Y) (hIso : IsIsometricOnAdjoin Y)
    (hGrp : ∀ t (Φ₁ : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c)), IsCompatibleFamily Y t Φ₁ → Φ₁.IsGroupLaw) :
    ∃ Z : PushedValuation X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c := by
  obtain ⟨hBig, hC⟩ := Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p H.inf
  have := hC
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc => by
    rw [NormedField.valuation_apply]; ext; simpa using hBig.triv c hc
  have hLH : PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ) := pointsExtendToHenselization hw
  have hP1 : ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ) := existsProductChart hw
  exact exists_pushedValuation_of_isFullValuation hLH hP1 Y H hIso hGrp (exists_isTransportFamily hN1 hN2 Y H) (exists_isTorusOfUnit_of_standingHypotheses Y H) (isFullValuation_fieldRange hLH hP1 Y H hIso)

end

theorem uniformizableAtImageAmbient : UniformNearness.ELUpFieldRangeOfHyp.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk K₀ j T N n nA a FF ℓA X Y H
  obtain ⟨hBig, hC⟩ := Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p hrk
  have := hC
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc => by
    rw [NormedField.valuation_apply]; ext; simpa using hBig.triv c hc
  exact hasLocalMonomialization_fieldRange (pointsExtendToHenselization hw) (existsProductChart hw) Y H (isIsometricOnAdjoin_of_standingHypotheses Y H)

theorem extendsPushedEmbeddingToFamilies_of_thetaPushAdditiveInHahnField (hN2 : ThetaPushAdditiveInHahnField.{u}) : ExtendsPushedEmbeddingToFamilies.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf K₀ j T hess hai hUnitMonomialForm hvff hfull N a ha n FF htor nA ℓA X he hcap Y hYF hYM
  have H : StandingHypotheses K₀ T a FF ℓA X Y := ⟨hinf, hess, hai, hUnitMonomialForm, hvff, hfull, ha, htor, he, hcap, hYF, hYM⟩
  exact exists_pushedValuation_of_isGroupLaw (UniformNearness.thetaPushNearShiftedPointInHahnField_of_elUpFieldRange uniformizableAtImageAmbient) hN2 Y H (isIsometricOnAdjoin_of_standingHypotheses Y H)
    (isGroupLaw_of_isCompatibleFamily Y H (uniformizableAtImageAmbient k κ p hinf K₀ j T N n nA a FF ℓA X Y H))

end ProductChartPushforward
end Desingularization.SemistableReduction.FormalFlows
