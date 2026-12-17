import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
import Desingularization.FunctorialResolution.JetTubes.WeightComponents.MembershipTests
import Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras.NormalLocalizations
import Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.Normalization
import Desingularization.Statements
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
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace PatchAtlas

variable {D : S.PatchAtlas}

theorem tCoordinate_mem_patchRing (a : Fin D.numPatches) : S.tCoordinate ∈ D.patchRing a := by
  exact base_le_baseChart a (JetSetup.coordinate_mem_base S _)

theorem centerSet_subset_patchRing (hD : D.IsAdmissible) (a : Fin D.numPatches) : ∀ s ∈ D.centerSet a, s ∈ D.patchRing a := by
  intro s hs
  exact hD.center_subset_baseChart a hs

theorem normal_patchRing (hD : D.IsAdmissible) (a : Fin D.numPatches) : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (D.patchRing a) := by
  exact ChartSubalgebras.normal_away
    (ChartSubalgebras.normal_away (CoefficientExtension.normal_normalize _) (hD.firstDenominator_mem a))
    (hD.secondDenominator_mem a)

theorem groupRing_patchRing_integrallyClosed (hD : D.IsAdmissible) (a : Fin D.numPatches) :
    ∀ z, IsIntegral (coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a)) z → z ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) := by
  intro z hz
  have h1 := CoefficientExtension.localizedExtension_one (k := k) (r := S.jetData.rank)
    (L := S.L + S.jetData.rank) (D.patchRing a)
  rw [← h1] at hz ⊢
  exact CoefficientExtension.mem_localizedExtension_of_isIntegral _ (normal_patchRing hD a)
    (isFrac_baseChart a) (one_mem _) hz

theorem coaction_normalizedBaseAlgebra_mem_groupRing_patchRing (hρ : IsRepresentation S.ρ) (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (a : Fin D.numPatches) :
    ∀ f ∈ S.normalizedBaseAlgebra, S.coaction hρ f ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) := by
  intro f hf
  exact CoefficientExtension.map_normalize_mem (S.coaction hρ) S.baseAlgebra _
    (groupRing_patchRing_integrallyClosed hD a) (hA0 D hD hF a) f hf

theorem coaction_patchRing_mem_localized_patchRing (hρ : IsRepresentation S.ρ) (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (a a' : Fin D.numPatches) :
    ∀ f ∈ D.patchRing a', S.coaction hρ f ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) (S.coaction hρ (D.patchDenominator a')) := by
  intro f hf
  refine map_baseChart_le hD (S.coaction hρ) _ (fun x hx => ?_) a' (Desingularization.Functorial.StableCharts.inv_mem_away _ _) f hf
  exact Desingularization.Functorial.StableCharts.mem_away_of_mem _ _
    (coaction_normalizedBaseAlgebra_mem_groupRing_patchRing hρ hA0 hD hF a x hx)

end PatchAtlas

open PatchAtlas in
theorem centerIdeal_coaction_stable (hρ : IsRepresentation S.ρ) (hP : S.CenterVanishingCoactionInvariant hρ) (hA0 : S.CoactionPreservesBaseAlgebra hρ) : S.CenterIdealCoactionStable hρ := by
  intro D hD hF a a' s hs
  have hT : ∀ y ∈ D.centerSet a, algebraMap S.AmbientFunctionField S.GroupFunctionField y ∈
      localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a)
        (S.coaction hρ (D.patchDenominator a')) := by
    intro y hy
    refine Desingularization.Functorial.StableCharts.mem_away_of_mem _ _ ?_
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨y, centerSet_subset_patchRing hD a y hy, rfl⟩))
  have hz := coaction_patchRing_mem_localized_patchRing hρ hA0 hD hF a a' s
    (centerSet_subset_patchRing hD a' s hs)
  rw [WeightComponents.comb_iff_mem_span hT hz]
  apply WeightComponents.mem_of_forall_local_algHom (k := k)
  intro Λ _ _ _ ψ hker
  have hiff := hP D hD hF a a' _ (CoefficientExtension.extRing_le_extRingAway le_rfl _)
    (Desingularization.Functorial.StableCharts.inv_mem_away _ _) Λ ψ
  refine hiff.mp (fun y hy hy' => ?_) s hs hz
  exact (RingHom.mem_ker).mp (hker (Ideal.subset_span ⟨y, hy, rfl⟩))

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
