import Desingularization.FunctorialResolution.JetTubes.HahnSeriesPoints.SmoothLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartPoints.StandardPatchRings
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

theorem coord_mem_blowupChart (a : Fin D.numPatches) (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) : S.ambientCoordinate v ∈ D.blowupChart a :=
  (Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.le_blowupChart _ _ _ : D.patchRing a ≤ D.blowupChart a) (base_le_baseChart a (le_normalize _ (Algebra.subset_adjoin (Or.inl ⟨v, rfl⟩))))

private theorem polynomialSubalgebra_le_blowupChart (a : Fin D.numPatches) : WeightComponents.polynomialSubalgebra k S.L S.jetData.rank ≤ D.blowupChart a := by
  rintro _ ⟨p, rfl⟩
  exact (Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.le_blowupChart _ _ _ : D.patchRing a ≤ D.blowupChart a) (base_le_baseChart a (le_normalize _ (S.algebraMap_mem_ambient p)))

theorem groupRing_le_localizedGroupRing (a : Fin D.numPatches) (h' : S.GroupFunctionField) :
    coordinateRing S.jetData.rank (S.L + S.jetData.rank) (WeightComponents.polynomialSubalgebra k S.L S.jetData.rank) ≤ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' :=
  extRing_le_extRingAway (polynomialSubalgebra_le_blowupChart a) h'

def blowupChartToLocalizedGroupRing (a : Fin D.numPatches) (h' : S.GroupFunctionField) : D.blowupChart a →ₐ[k] localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' :=
  ((IsScalarTower.toAlgHom k S.AmbientFunctionField S.GroupFunctionField).comp (D.blowupChart a).val).codRestrict _ (fun z => algebraMap_mem_of_mem_patchRing a h' z.2)

private theorem blowupChartToLocalizedGroupRing_val (a : Fin D.numPatches) (h' : S.GroupFunctionField) (z : D.blowupChart a) :
    (blowupChartToLocalizedGroupRing a h' z : S.GroupFunctionField) = algebraMap S.AmbientFunctionField S.GroupFunctionField z := rfl

variable (hρ : IsRepresentation S.ρ)

def translatedBlowupChartMap (a a' : Fin D.numPatches) (h' : S.GroupFunctionField)
    (hα : ∀ z ∈ D.blowupChart a', S.coaction hρ z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h') :
    D.blowupChart a' →ₐ[k] localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' :=
  ((S.coaction hρ).comp (D.blowupChart a').val).codRestrict _ (fun z => hα z z.2)

private theorem translatedBlowupChartMap_val (a a' : Fin D.numPatches) (h' : S.GroupFunctionField)
    (hα : ∀ z ∈ D.blowupChart a', S.coaction hρ z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h') (z : D.blowupChart a') :
    (translatedBlowupChartMap hρ a a' h' hα z : S.GroupFunctionField) = S.coaction hρ z := rfl

theorem apply_translatedBlowupChartMap_coord (a a' : Fin D.numPatches) (h' : S.GroupFunctionField)
    (hα : ∀ z ∈ D.blowupChart a', S.coaction hρ z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h')
    {Λ : Type u} [CommRing Λ] [Algebra k Λ] (y : localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' →ₐ[k] Λ)
    (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) :
    y (translatedBlowupChartMap hρ a a' h' hα ⟨S.ambientCoordinate v, coord_mem_blowupChart a' v⟩) =
      S.actOnPoint (WeightComponents.groupPoint (groupRing_le_localizedGroupRing a h') y) (WeightComponents.firstUnitPoint (groupRing_le_localizedGroupRing a h') y) (WeightComponents.secondUnitPoint (groupRing_le_localizedGroupRing a h') y) (WeightComponents.firstTranslationPoint (groupRing_le_localizedGroupRing a h') y)
        (WeightComponents.secondTranslationPoint (groupRing_le_localizedGroupRing a h') y) (fun w => y (blowupChartToLocalizedGroupRing a h' ⟨S.ambientCoordinate w, coord_mem_blowupChart a w⟩)) v := by
  have e := S.coaction_eq_actionOnPoints hρ (groupRing_le_localizedGroupRing a h') y (X v)
  rw [aeval_X] at e
  exact e

theorem apply_unitCoordinate (a : Fin D.numPatches) (h' : S.GroupFunctionField) {Λ : Type u} [CommRing Λ] [Algebra k Λ]
    (y : localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' →ₐ[k] Λ) :
    ((WeightComponents.firstUnitPoint (groupRing_le_localizedGroupRing a h') y : Λˣ) : Λ) = y ⟨Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus), u_mem_localizedRing a h'⟩ :=
  WeightComponents.firstUnitPoint_val (groupRing_le_localizedGroupRing a h') y

section

variable {a : Fin D.numPatches} {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0}
  {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
  {b : S.DilatationPolynomialRing h} {hb : toField hh b ≠ 0} {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)}

private theorem IsStandardPatch.patchRing_eq (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) : D.patchRing a = localizedChart hh b :=
  hP.2.2.2.2.2.2.2.2.1

private theorem IsStandardPatch.blowupChart_eq (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) : D.blowupChart a = idealBlowupChart hh 𝔞 b :=
  hP.2.2.2.2.2.2.2.2.2.1

private theorem standardPatchRing_le_blowupChart (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) : localizedChart hh b ≤ D.blowupChart a := by
  rw [← hP.patchRing_eq]; exact (Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.le_blowupChart _ _ _ : D.patchRing a ≤ D.blowupChart a)

private theorem toFunctionField_mem_blowupChart (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) (z : S.DilatationPolynomialRing h) : toField hh z ∈ D.blowupChart a :=
  standardPatchRing_le_blowupChart hP (toField_mem_localizedChart hh b z)

private theorem standardChartMap_mem_blowupChart_of_isStandardPatch (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) (z : S.normalizedChart h 𝔞 b) :
    blowupRingToField hh 𝔞 b hb z ∈ D.blowupChart a := by
  rw [hP.blowupChart_eq]; exact blowupRingToField_mem hh 𝔞 b hb z

private theorem chart_point_lifts_of_isStandardPatch (hSL : SmoothLiftingModPow.{u}) (hL62 : S.SmoothChartsExist) (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf)
    {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ) (w : D.blowupChart a →ₐ[k] HahnRing κ) :
    ∃ (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))),
      (∀ z : S.DilatationPolynomialRing h, (IsLocalization.Away.lift _ hu).comp φ z = w ⟨toField hh z, toFunctionField_mem_blowupChart hP z⟩) ∧
      S.tValue ξ = w ⟨S.tCoordinate, mem_patchRing_T a⟩ ∧
      (∀ l, S.constantValues ξ l = w ⟨S.ambientCoordinate (Sum.inl l), coord_mem_blowupChart a _⟩) ∧
      ∀ j, S.xValues ξ j = w ⟨S.ambientCoordinate (Sum.inr (Sum.inr j)), coord_mem_blowupChart a _⟩ := by
  have hhB : h ∈ S.quotientIdealA := hP.1
  have hL : S.IsCoordinateCompatible h φ := hP.2.1
  let θ : localizedChart hh b →ₐ[k] HahnRing κ := w.comp (Subalgebra.inclusion (standardPatchRing_le_blowupChart hP))
  obtain ⟨ξ, hu, hl⟩ := S.exists_lift_of_smooth hSL hL62 hhB hL hκ (θ.comp (ChartPoints.patchRestriction hh b))
  have hl' : (IsLocalization.Away.lift _ hu).comp φ = ((AlgHom.id k (HahnRing κ) : HahnRing κ →ₐ[k] HahnRing κ) : HahnRing κ →+* HahnRing κ).comp
      ((θ.comp (ChartPoints.patchRestriction hh b) : S.DilatationPolynomialRing h →ₐ[k] HahnRing κ) : S.DilatationPolynomialRing h →+* HahnRing κ) := hl
  refine ⟨ξ, hu, fun z => ?_, ?_, fun l => ?_, fun j => ?_⟩
  · rw [hl]; rfl
  · rw [ChartPoints.frame_tValue_eq_of_compatible φ θ (AlgHom.id k (HahnRing κ)) ξ hu hL hl']; rfl
  · rw [ChartPoints.frame_coord_eq_of_compatible φ θ (AlgHom.id k (HahnRing κ)) ξ hu hL hl' l]; rfl
  · rw [ChartPoints.frame_xValue_eq_of_compatible φ θ (AlgHom.id k (HahnRing κ)) ξ hu hL hl' j]; rfl

private theorem standardChartMap_algebraMap (c : k) : blowupRingToField hh 𝔞 b hb (algebraMap k (S.normalizedChart h 𝔞 b) c) = algebraMap k S.AmbientFunctionField c := by
  show localizedRingToField hh b hb ((algebraMap k (S.normalizedChart h 𝔞 b) c : S.normalizedChart h 𝔞 b) : S.ParameterAwayLocalization h b) = _
  rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply k (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b), localizedRingToField_algebraMap]
  exact ChartPoints.toFunctionField_algebraMap hh c

def toBlowupChart (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) : S.normalizedChart h 𝔞 b →ₐ[k] D.blowupChart a where
  toFun z := ⟨blowupRingToField hh 𝔞 b hb z, standardChartMap_mem_blowupChart_of_isStandardPatch hP z⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext ((blowupRingToField hh 𝔞 b hb).map_add x y)
  commutes' c := Subtype.ext (standardChartMap_algebraMap c)

private theorem toBlowupChart_val (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) (z : S.normalizedChart h 𝔞 b) :
    (toBlowupChart hP z : S.AmbientFunctionField) = blowupRingToField hh 𝔞 b hb z := rfl

private theorem toBlowupChart_tCoordinate (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) :
    toBlowupChart hP (S.normalizedChartParameter h 𝔞 b) = ⟨S.tCoordinate, mem_patchRing_T a⟩ :=
  Subtype.ext (by
    show localizedRingToField hh b hb (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h)) = S.tCoordinate
    rw [localizedRingToField_algebraMap, toField_parameter])

private theorem toBlowupChart_inclusion (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) (z : S.DilatationPolynomialRing h) :
    toBlowupChart hP (S.toNormalizedChart h 𝔞 b z) = ⟨toField hh z, toFunctionField_mem_blowupChart hP z⟩ :=
  Subtype.ext (localizedRingToField_algebraMap hh b hb z)

def blowupChartPoint (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) {κ : Type u} [Field κ] [Algebra k κ]
    (w : D.blowupChart a →ₐ[k] HahnRing κ) (h0 : w ⟨S.tCoordinate, mem_patchRing_T a⟩ ≠ 0) (h1 : hahnNorm (w ⟨S.tCoordinate, mem_patchRing_T a⟩) < 1) :
    HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b) where
  toAlgHom := w.comp (toBlowupChart hP)
  parameter_ne_zero := by rw [AlgHom.comp_apply, toBlowupChart_tCoordinate]; exact h0
  hahnNorm_parameter_lt_one := by rw [AlgHom.comp_apply, toBlowupChart_tCoordinate]; exact h1

private theorem blowupChartPoint_apply (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) {κ : Type u} [Field κ] [Algebra k κ]
    (w : D.blowupChart a →ₐ[k] HahnRing κ) (h0 : w ⟨S.tCoordinate, mem_patchRing_T a⟩ ≠ 0) (h1 : hahnNorm (w ⟨S.tCoordinate, mem_patchRing_T a⟩) < 1)
    (z : S.normalizedChart h 𝔞 b) : (blowupChartPoint hP w h0 h1).toAlgHom z = w (toBlowupChart hP z) := rfl

private theorem blowupChartPoint_lies_over_of_frame_point (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) {κ : Type u} [Field κ] [Algebra k κ]
    (w : D.blowupChart a →ₐ[k] HahnRing κ) (h0 : w ⟨S.tCoordinate, mem_patchRing_T a⟩ ≠ 0) (h1 : hahnNorm (w ⟨S.tCoordinate, mem_patchRing_T a⟩) < 1)
    (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hξ : ∀ z : S.DilatationPolynomialRing h, (IsLocalization.Away.lift _ hu).comp φ z = w ⟨toField hh z, toFunctionField_mem_blowupChart hP z⟩)
    (z : S.DilatationPolynomialRing h) : (blowupChartPoint hP w h0 h1).toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z := by
  rw [blowupChartPoint_apply, toBlowupChart_inclusion, hξ]

def StandardChartMapsIntoBlowupChart : Prop :=
  ∀ {a : Fin D.numPatches} {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0}
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
    {b : S.DilatationPolynomialRing h} {hb : toField hh b ≠ 0} {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)}
    (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) (z : S.normalizedChart h 𝔞 b), blowupRingToField hh 𝔞 b hb z ∈ D.blowupChart a

theorem standardChartMap_mem_blowupChart : D.StandardChartMapsIntoBlowupChart := by
  intro _ _ _ _ _ _ _ _ _ _ _ hP z
  exact standardChartMap_mem_blowupChart_of_isStandardPatch hP z

def ChartPointsLift : Prop :=
  ∀ {a : Fin D.numPatches} {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0}
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
    {b : S.DilatationPolynomialRing h} {hb : toField hh b ≠ 0} {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)}
    (_hSL : SmoothLiftingModPow.{u}) (_hL62 : S.SmoothChartsExist) (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf)
    {κ : Type u} [Field κ] [Algebra k κ] (_hκ : IsAlgClosed κ) (w : D.blowupChart a →ₐ[k] HahnRing κ),
    ∃ (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))),
      (∀ z : S.DilatationPolynomialRing h, (IsLocalization.Away.lift _ hu).comp φ z = w ⟨toField hh z, toFunctionField_mem_blowupChart hP z⟩) ∧
      S.tValue ξ = w ⟨S.tCoordinate, mem_patchRing_T a⟩ ∧
      (∀ l, S.constantValues ξ l = w ⟨S.ambientCoordinate (Sum.inl l), coord_mem_blowupChart a _⟩) ∧
      ∀ j, S.xValues ξ j = w ⟨S.ambientCoordinate (Sum.inr (Sum.inr j)), coord_mem_blowupChart a _⟩

theorem chart_points_lift : D.ChartPointsLift := by
  intro _ _ _ _ _ _ _ _ _ _ _ hSL hL62 hP κ _ _ hκ w
  exact chart_point_lifts_of_isStandardPatch hSL hL62 hP hκ w

def BlowupChartPointLiesOver : Prop :=
  ∀ {a : Fin D.numPatches} {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0}
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
    {b : S.DilatationPolynomialRing h} {hb : toField hh b ≠ 0} {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)}
    (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) {κ : Type u} [Field κ] [Algebra k κ]
    (w : D.blowupChart a →ₐ[k] HahnRing κ) (h0 : w ⟨S.tCoordinate, mem_patchRing_T a⟩ ≠ 0) (h1 : hahnNorm (w ⟨S.tCoordinate, mem_patchRing_T a⟩) < 1)
    (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (_hξ : ∀ z : S.DilatationPolynomialRing h, (IsLocalization.Away.lift _ hu).comp φ z = w ⟨toField hh z, toFunctionField_mem_blowupChart hP z⟩)
    (z : S.DilatationPolynomialRing h), (blowupChartPoint hP w h0 h1).toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z

theorem blowupChartPoint_lies_over : D.BlowupChartPointLiesOver := by
  intro _ _ _ _ _ _ _ _ _ _ _ hP κ _ _ w h0 h1 ξ hu hξ z
  exact blowupChartPoint_lies_over_of_frame_point hP w h0 h1 ξ hu hξ z

end

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
