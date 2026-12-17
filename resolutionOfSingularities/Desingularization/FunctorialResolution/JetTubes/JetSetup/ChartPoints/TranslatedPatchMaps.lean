import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartPoints.StandardPatchRings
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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace ChartPoints

variable {D : S.PatchAtlas}

theorem tCoordinate_mem_patchRing (a : Fin D.numPatches) : S.tCoordinate ∈ D.patchRing a := by
  exact PatchAtlas.base_le_baseChart a (le_normalize _ (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)))

theorem centerSet_subset_patchRing (hD : D.IsAdmissible) (a : Fin D.numPatches) : D.centerSet a ⊆ D.patchRing a := by
  intro s hs
  simp only [PatchAtlas.centerSet, Set.mem_insert_iff, Set.mem_range] at hs
  rcases hs with rfl | ⟨i, rfl⟩
  · exact pow_mem (tCoordinate_mem_patchRing a) _
  · exact hD.centerGenerator_mem a i

theorem polynomialSubalgebra_le_patchRing (a : Fin D.numPatches) : WeightComponents.polynomialSubalgebra k S.L S.jetData.rank ≤ D.patchRing a := by
  rintro _ ⟨p, rfl⟩
  refine PatchAtlas.base_le_baseChart a (le_normalize _ ?_)
  induction p using MvPolynomial.induction_on with
  | C c => exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p w hp => rw [map_mul]; exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (Or.inl ⟨w, rfl⟩))

theorem groupRing_patchRing_integrallyClosed (hD : D.IsAdmissible) (a : Fin D.numPatches) :
    ∀ z, IsIntegral (coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a)) z → z ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) := by
  intro z hz
  have hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (D.patchRing a) :=
    ChartSubalgebras.normal_away (ChartSubalgebras.normal_away (normal_normalize _) (hD.firstDenominator_mem a))
      (hD.secondDenominator_mem a)
  have h1 : (1 : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) := Subalgebra.one_mem _
  rw [← localizedExtension_one] at hz ⊢
  exact mem_localizedExtension_of_isIntegral _ hN (PatchAtlas.isFrac_baseChart a) h1 hz

variable {hρ : IsRepresentation S.ρ} {a a' : Fin D.numPatches} {R : Subalgebra k S.GroupFunctionField}

theorem coaction_mem_of_inv_translatedDenominator_mem (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) ≤ R)
    (hp : (S.coaction hρ (D.patchDenominator a'))⁻¹ ∈ R) : ∀ f ∈ D.patchRing a', S.coaction hρ f ∈ R := by
  refine PatchAtlas.map_baseChart_le hD (S.coaction hρ) R (fun x hx => hR ?_) a' hp
  exact map_normalize_mem (S.coaction hρ) S.baseAlgebra _ (groupRing_patchRing_integrallyClosed hD a) (hA0 D hD hF a) x hx

def patchRingToRing (hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) ≤ R) : D.patchRing a →ₐ[k] R :=
  ((IsScalarTower.toAlgHom k S.AmbientFunctionField S.GroupFunctionField).comp (D.patchRing a).val).codRestrict R (fun z => hR (algebraMap_mem_extRing _ z.2))

variable (hρ) in
def translatedPatchMap (hα : ∀ f ∈ D.patchRing a', S.coaction hρ f ∈ R) : D.patchRing a' →ₐ[k] R :=
  ((S.coaction hρ).comp (D.patchRing a').val).codRestrict R (fun z => hα z z.2)

theorem groupRing_le_of_patchRing_le (hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) ≤ R) : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (WeightComponents.polynomialSubalgebra k S.L S.jetData.rank) ≤ R := by
  exact le_trans (extRing_mono (polynomialSubalgebra_le_patchRing a)) hR

variable {Λ : Type u} [CommRing Λ] [Algebra k Λ]

theorem apply_patchRingToRing_coord (hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) ≤ R) (ψ : R →ₐ[k] Λ) (w : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank)
    (hw : S.ambientCoordinate w ∈ D.patchRing a) : ψ (patchRingToRing hR ⟨S.ambientCoordinate w, hw⟩) = WeightComponents.coordinatePoint (groupRing_le_of_patchRing_le hR) ψ w := rfl

theorem apply_translatedPatchMap_coord (hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) ≤ R) (hα : ∀ f ∈ D.patchRing a', S.coaction hρ f ∈ R) (ψ : R →ₐ[k] Λ)
    (w : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) (hw : S.ambientCoordinate w ∈ D.patchRing a') :
    ψ (translatedPatchMap hρ hα ⟨S.ambientCoordinate w, hw⟩) = WeightComponents.actionOnPoints S.ρ S.M (WeightComponents.groupPoint (groupRing_le_of_patchRing_le hR) ψ) (WeightComponents.firstUnitPoint (groupRing_le_of_patchRing_le hR) ψ) (WeightComponents.secondUnitPoint (groupRing_le_of_patchRing_le hR) ψ)
      (WeightComponents.firstTranslationPoint (groupRing_le_of_patchRing_le hR) ψ) (WeightComponents.secondTranslationPoint (groupRing_le_of_patchRing_le hR) ψ) (WeightComponents.coordinatePoint (groupRing_le_of_patchRing_le hR) ψ) w := by
  exact WeightComponents.coaction_coordinate_at_point (groupRing_le_of_patchRing_le hR) S.ρ hρ S.M ψ w

theorem translated_t_eq_unit_mul (hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) ≤ R) (hα : ∀ f ∈ D.patchRing a', S.coaction hρ f ∈ R) (ψ : R →ₐ[k] Λ) :
    ψ (translatedPatchMap hρ hα ⟨S.tCoordinate, tCoordinate_mem_patchRing a'⟩) = (WeightComponents.firstUnitPoint (groupRing_le_of_patchRing_le hR) ψ : Λ) * ψ (patchRingToRing hR ⟨S.tCoordinate, tCoordinate_mem_patchRing a⟩) := by
  exact apply_translatedPatchMap_coord hR hα ψ (Sum.inr (Sum.inl ())) (tCoordinate_mem_patchRing a')

theorem t_pow_eq_zero_of_center_vanishes (hD : D.IsAdmissible) (hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) ≤ R) (ψ : R →ₐ[k] Λ)
    (h : ∀ s ∈ D.centerSet a, ∀ hs : algebraMap S.AmbientFunctionField S.GroupFunctionField s ∈ R, ψ ⟨_, hs⟩ = 0) :
    ψ (patchRingToRing hR ⟨S.tCoordinate, tCoordinate_mem_patchRing a⟩) ^ S.innerBound = 0 := by
  rw [← map_pow, ← map_pow]
  exact h _ (Set.mem_insert _ _) _

theorem t_pow_eq_zero_of_translated_center_vanishes (hD : D.IsAdmissible) (hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) ≤ R) (hα : ∀ f ∈ D.patchRing a', S.coaction hρ f ∈ R)
    (ψ : R →ₐ[k] Λ) (h : ∀ s ∈ D.centerSet a', ∀ hs : S.coaction hρ s ∈ R, ψ ⟨_, hs⟩ = 0) :
    ψ (patchRingToRing hR ⟨S.tCoordinate, tCoordinate_mem_patchRing a⟩) ^ S.innerBound = 0 := by
  have hR' := groupRing_le_of_patchRing_le hR
  have hmem : S.coaction hρ S.tCoordinate ∈ R := WeightComponents.coaction_mem hR' S.ρ hρ S.M (MvPolynomial.X (Sum.inr (Sum.inl ())))
  have key : ψ ⟨S.coaction hρ S.tCoordinate, hmem⟩ = (WeightComponents.firstUnitPoint hR' ψ : Λ) * ψ (patchRingToRing hR ⟨S.tCoordinate, tCoordinate_mem_patchRing a⟩) :=
    WeightComponents.coaction_coordinate_at_point hR' S.ρ hρ S.M ψ (Sum.inr (Sum.inl ()))
  have hs : S.coaction hρ (S.tCoordinate ^ S.innerBound) ∈ R := by
    rw [map_pow]; exact pow_mem hmem _
  have h0 := h _ (Set.mem_insert _ _) hs
  have e : (⟨S.coaction hρ (S.tCoordinate ^ S.innerBound), hs⟩ : R) = ⟨S.coaction hρ S.tCoordinate, hmem⟩ ^ S.innerBound := by
    apply Subtype.ext; simp only [SubmonoidClass.coe_pow, map_pow]
  rw [e, map_pow, key, mul_pow] at h0
  exact ((WeightComponents.firstUnitPoint hR' ψ).isUnit.pow _).mul_right_eq_zero.mp h0

theorem translated_t_pow_eq_zero_of_t_pow_eq_zero (hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) ≤ R) (hα : ∀ f ∈ D.patchRing a', S.coaction hρ f ∈ R) (ψ : R →ₐ[k] Λ)
    (N : ψ (patchRingToRing hR ⟨S.tCoordinate, tCoordinate_mem_patchRing a⟩) ^ S.innerBound = 0) : ψ (translatedPatchMap hρ hα ⟨S.tCoordinate, tCoordinate_mem_patchRing a'⟩) ^ S.innerBound = 0 := by
  rw [translated_t_eq_unit_mul hR hα ψ, mul_pow, N, mul_zero]

private theorem isUnit_tCoordinate_of_isTrivialPatch {b : Fin D.numPatches} (hT : D.IsTrivialPatch b) :
    IsUnit (⟨S.tCoordinate, tCoordinate_mem_patchRing b⟩ : D.patchRing b) := by
  have hinv : S.tCoordinate⁻¹ ∈ D.patchRing b := by
    obtain ⟨h1, -⟩ := hT
    show S.tCoordinate⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away S.normalizedBaseAlgebra (D.firstDenominator b)) (D.secondDenominator b)
    rw [h1]
    exact ChartSubalgebras.le_away _ _ (ChartSubalgebras.inv_mem_away _ _)
  refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : D.patchRing b) (Subtype.ext ?_)
  exact mul_inv_cancel₀ (ParameterChart.parameter_ne_zero S)

theorem false_of_isTrivialPatch_of_t_pow_eq_zero [IsLocalRing Λ] (hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) ≤ R) (ψ : R →ₐ[k] Λ)
    (hT : D.IsTrivialPatch a) (N : ψ (patchRingToRing hR ⟨S.tCoordinate, tCoordinate_mem_patchRing a⟩) ^ S.innerBound = 0) : False := by
  exact (((isUnit_tCoordinate_of_isTrivialPatch hT).map (patchRingToRing hR)).map ψ |>.pow S.innerBound).ne_zero N

theorem false_of_translated_isTrivialPatch [IsLocalRing Λ] (hD : D.IsAdmissible) (hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) ≤ R)
    (hp : (S.coaction hρ (D.patchDenominator a'))⁻¹ ∈ R) (hα : ∀ f ∈ D.patchRing a', S.coaction hρ f ∈ R) (ψ : R →ₐ[k] Λ)
    (hT : D.IsTrivialPatch a') (N : ψ (patchRingToRing hR ⟨S.tCoordinate, tCoordinate_mem_patchRing a⟩) ^ S.innerBound = 0) : False := by
  exact (((isUnit_tCoordinate_of_isTrivialPatch hT).map (translatedPatchMap hρ hα)).map ψ |>.pow S.innerBound).ne_zero
    (translated_t_pow_eq_zero_of_t_pow_eq_zero hR hα ψ N)

theorem centerSet_vanishes_iff_standard_center_vanishes (hD : D.IsAdmissible) {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0} {𝔞 : Ideal (S.DilatationPolynomialRing h)}
    {b : S.DilatationPolynomialRing h} (hX : D.patchRing a = localizedChart hh b)
    (hsp : _root_.Desingularization.LogRegularModels.spanIn (D.patchRing a) (D.centerSet a) = _root_.Desingularization.LogRegularModels.spanIn (D.patchRing a) (insert (S.tCoordinate ^ S.innerBound) (toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h)))))
    (θ : D.patchRing a →ₐ[k] Λ) :
    (∀ s (hs : s ∈ D.centerSet a), θ ⟨s, centerSet_subset_patchRing hD a hs⟩ = 0) ↔
      θ ⟨S.tCoordinate ^ S.innerBound, pow_mem (tCoordinate_mem_patchRing a) _⟩ = 0 ∧
        ∀ z ∈ 𝔞, (θ.comp (Subalgebra.inclusion hX.ge)) (patchRestriction hh b z) = 0 := by
  have h2 : insert (S.tCoordinate ^ S.innerBound) (toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h))) ⊆ D.patchRing a := by
    intro s hs
    rcases hs with rfl | ⟨z, -, rfl⟩
    · exact pow_mem (tCoordinate_mem_patchRing a) _
    · rw [hX]; exact toField_mem_localizedChart hh b z
  rw [HahnSeriesPoints.vanish_on_iff_of_spanIn_eq θ (centerSet_subset_patchRing hD a) h2 hsp]
  constructor
  · intro H
    exact ⟨H _ (Set.mem_insert _ _), fun z hz => H _ (Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩)⟩
  · rintro ⟨H1, H2⟩ s hs
    rcases hs with rfl | ⟨z, hz, rfl⟩
    · exact H1
    · exact H2 z hz

end ChartPoints

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
