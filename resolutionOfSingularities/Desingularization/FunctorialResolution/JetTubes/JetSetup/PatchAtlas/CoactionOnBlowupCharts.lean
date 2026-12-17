import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.ParameterCoaction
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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.JetTubes.CoefficientExtension MvPolynomial

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace PatchAtlas

variable {D : S.PatchAtlas}

theorem isFrac_blowupChart (a : Fin D.numPatches) : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (D.blowupChart a) := fraction_subalgebra_mono ((Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.le_blowupChart _ _ _ : D.patchRing a ≤ D.blowupChart a)) (isFrac_baseChart a)

theorem normal_blowupChart (a : Fin D.numPatches) : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (D.blowupChart a) := normal_normalize _

theorem localizedGroupRing_blowupChart_integrallyClosed (a : Fin D.numPatches) {h' : S.GroupFunctionField} (hh' : h' ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a)) :
    ∀ z, IsIntegral (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h') z → z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' :=
  fun _ hz => mem_localizedExtension_of_isIntegral _ (normal_blowupChart a) (isFrac_blowupChart a) hh' hz

variable (hρ : IsRepresentation S.ρ)

theorem coaction_normalizedBaseAlgebra_mem_groupRing_blowupChart (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (a : Fin D.numPatches) :
    ∀ f ∈ S.normalizedBaseAlgebra, S.coaction hρ f ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) := by
  have hR : ∀ z, IsIntegral (coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a)) z → z ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) := by
    intro z hz
    rw [← localizedExtension_one] at hz ⊢
    exact localizedGroupRing_blowupChart_integrallyClosed a (one_mem _) z hz
  exact map_normalize_mem (S.coaction hρ) S.baseAlgebra _ hR (fun x hx => extRing_mono ((Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.le_blowupChart _ _ _ : D.patchRing a ≤ D.blowupChart a)) (hA0 D hD hF a x hx))

theorem coaction_patchRing_mem_localized_blowupChart (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (a a' : Fin D.numPatches) :
    ∀ x ∈ D.patchRing a', S.coaction hρ x ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a')) :=
  map_baseChart_le hD (S.coaction hρ) _ (fun x hx => Desingularization.Functorial.StableCharts.mem_away_of_mem _ _ (coaction_normalizedBaseAlgebra_mem_groupRing_blowupChart hρ hA0 hD hF a x hx)) a' (Desingularization.Functorial.StableCharts.inv_mem_away _ _)

theorem coaction_blowupChart_mem_localized_blowupChart (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hSA : S.CenterIdealCoactionStable hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (a a' : Fin D.numPatches) :
    ∀ z ∈ D.blowupChart a', S.coaction hρ z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a')) := by
  set R := localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a')) with hRdef
  have hRX : localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) (S.coaction hρ (D.patchDenominator a')) ≤ R :=
    extRingAway_le (extRing_le_extRingAway ((Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.le_blowupChart _ _ _ : D.patchRing a ≤ D.blowupChart a)) _) (Desingularization.Functorial.StableCharts.inv_mem_away _ _)
  have hp : S.coaction hρ (D.patchDenominator a') ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) :=
    coaction_normalizedBaseAlgebra_mem_groupRing_blowupChart hρ hA0 hD hF a _ (patchDenominator_mem_base hD a')
  refine map_normalize_mem (S.coaction hρ) _ R (localizedGroupRing_blowupChart_integrallyClosed a hp) ?_
  have hle : Algebra.adjoin k ((D.patchRing a' : Set S.AmbientFunctionField) ∪ (fun f => f / S.tCoordinate ^ S.innerBound) '' D.centerSet a') ≤
      R.comap (S.coaction hρ) := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact coaction_patchRing_mem_localized_blowupChart hρ hA0 hD hF a a' x hx
    · obtain ⟨E, _, y, d, hy, hd, hfE⟩ := hSA D hD hF a a' f hf
      have e : S.coaction hρ (f / S.tCoordinate ^ S.innerBound) =
          ∑ e, (d e * ((Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus))⁻¹) ^ S.innerBound) * algebraMap S.AmbientFunctionField S.GroupFunctionField (y e / S.tCoordinate ^ S.innerBound) := by
        rw [map_div₀, map_pow, S.coaction_T hρ, hfE, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        have h1 := S.algebraMap_T_ne_zero
        have h2 := u_ne_zero S
        rw [map_div₀, map_pow]
        field_simp
        rw [mul_pow, one_div, inv_pow]
        field_simp
      show S.coaction hρ (f / S.tCoordinate ^ S.innerBound) ∈ R
      rw [e]
      refine sum_mem (fun e _ => mul_mem (mul_mem (hRX (hd e)) (pow_mem (u_inv_mem_localizedRing a _) _)) ?_)
      exact algebraMap_mem_of_mem_patchRing a _ (le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨y e, hy e, rfl⟩)))
  exact fun x hx => hle hx

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
