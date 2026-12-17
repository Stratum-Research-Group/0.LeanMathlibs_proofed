import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoherentCenters
import Desingularization.FunctorialResolution.JetTubes.CoactionActions
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem chart_ideal_conclusion (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (hH : S.FullHypotheses T6 hρ) (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u})
    (D : S.PatchAtlas) (hG : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (hC : D.IsCovering) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2))
    {Λ : Type} (ci cj : Λ → D.ChartIndex) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)
    (hch : ∀ i, Desingularization.LogRegularModels.IsAffineChart (D.affineChart i) ∧ Desingularization.LogRegularModels.spec (D.affineChart i) ⊆ F.X)
    (hinv : ∀ R ∈ F.X, (S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹ ∈ R → ∃ (B : Subalgebra k S.AmbientFunctionField), B = Algebra.adjoin k
        (Set.range S.ambientCoordinate ∪ {(S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹}) ∧ R ∈ Desingularization.LogRegularModels.spec B)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ : ℕ) (hER : S.EquivariantResolvingIdeal (extendedGammaData S.ρ hρ S.M) (extendedCoaction S.ρ hρ S.M) F D.affineChart ci cj hh J)
    (hTk : ∀ R ∈ F.X, S.ambientCoordinate (Sum.inr (Sum.inl ())) ^ k₀ ∈ J R) :
    ∃ d : ℕ, 1 ≤ d ∧ S.TubeChartCondition T6 D.affineChart J k₀ d ∧ Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealCondition S T6 D.affineChart J k₀ d := by
  obtain ⟨d, hd1, hdP⟩ := S.powers_snc_of_equivariantResolvingIdeal (extendedGammaData S.ρ hρ S.M)
    (extendedCoaction S.ρ hρ S.M) F D.affineChart (PatchAtlas.coordinate_mem_affineChart D) ci cj hh hch J hER
  have hSup : S.SupNormsCoherent D.affineChart (PatchAtlas.coordinate_mem_affineChart D) J := by
    intro κ _ _ _ i i' y y' hyy hpos _
    refine ValuationCenters.coherent_of_charts (κ := κ) F.X F.var D.affineChart
      (PatchAtlas.coordinate_mem_affineChart D) (Sum.inr (Sum.inl ())) hch hinv J hER.1.1 i i' y y' hyy ?_
    intro h0
    rw [h0, Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero] at hpos
    exact lt_irrefl _ hpos
  have hT : S.TubeChartCondition T6 D.affineChart J k₀ d :=
    hH.chart_ideal_comparison D.affineChart (PatchAtlas.coordinate_mem_affineChart D) F hch J k₀ d hTk
      (hH.chart_maps D hG hF hC) hdP hSup
  exact ⟨d, hd1, hT, hY3 k A K Q q m S T6 D.ChartIndex D.affineChart J k₀ d hT⟩

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
