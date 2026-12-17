import Desingularization.FunctorialResolution.JetTubes.JetSetup.MapsToFunctionField
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

lemma toFunctionField_C_algebraMap_polynomial {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (p : S.ParameterPolynomialRing) :
    toField hh (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) = S.polynomialEmbed p := by
  rw [toField.eq_1, MvPolynomial.eval₂Hom_C, subringToField.eq_1, RingHom.comp_apply]
  have hval : (S.chartDilatation h).val.toRingHom (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)) =
      algebraMap (S.LocalizedParameterRing h)
        (Localization.Away ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable))
        (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p) := rfl
  rw [hval, parameterAwayToField.eq_1, IsLocalization.Away.lift_eq, awayToField_algebraMap]

lemma toFunctionField_C_algebraMap_localization {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (y : S.LocalizedParameterRing h) :
    toField hh (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) y)) = awayToField hh y := by
  rw [toField.eq_1, MvPolynomial.eval₂Hom_C, subringToField.eq_1, RingHom.comp_apply]
  have hval : (S.chartDilatation h).val.toRingHom (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) y) =
      algebraMap (S.LocalizedParameterRing h)
        (Localization.Away ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable)) y := rfl
  rw [hval, parameterAwayToField.eq_1, IsLocalization.Away.lift_eq]

def toFunctionFieldRange {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) : Subalgebra k S.AmbientFunctionField where
  carrier := Set.range (toField hh)
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul _ _ _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ _ _⟩
  algebraMap_mem' := fun c => ⟨MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (algebraMap k S.ParameterPolynomialRing c))), by
    rw [toFunctionField_C_algebraMap_polynomial, AlgHom.commutes]⟩

lemma initialAlgebra_le_toFunctionFieldRange {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) : S.baseAlgebra ≤ toFunctionFieldRange hh := by
  have hspan : Ideal.span (↑S.baseIdealGenerators : Set (MvPolynomial (Fin S.L) k)) = S.quotientIdealI := by
    unfold JetSetup.baseIdealGenerators
    generalize_proofs hfg
    exact Classical.choose_spec hfg
  unfold JetSetup.baseAlgebra
  rw [Algebra.adjoin_le_iff]
  rintro x (⟨v, rfl⟩ | ⟨p, hp, rfl⟩)
  · rcases v with i | u | j
    · refine ⟨MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
        (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.X (Sum.inl i)))), ?_⟩
      rw [toFunctionField_C_algebraMap_polynomial, JetSetup.polynomialEmbed.eq_1]
      simp [JetSetup.ambientCoordinate]
    · refine ⟨S.chartParameter h, ?_⟩
      rw [toField_parameter]
    · refine ⟨MvPolynomial.X j, ?_⟩
      rw [toField.eq_1, MvPolynomial.eval₂Hom_X']
  · have hpI : p ∈ S.quotientIdealI := hspan ▸ Ideal.subset_span hp
    have hw : algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl p) ∈
        S.dilatationCenter h :=
      Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hpI))
    have hx : algebraMap (S.LocalizedParameterRing h)
        (Localization.Away ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable))
        (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl p)) *
        IsLocalization.Away.invSelf ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable) ^ S.M
        ∈ S.chartDilatation h := by
      unfold JetSetup.chartDilatation FormalTubes.dilatation
      exact Algebra.subset_adjoin ⟨_, hw, rfl⟩
    refine ⟨MvPolynomial.C ⟨_, hx⟩, ?_⟩
    rw [toField.eq_1, MvPolynomial.eval₂Hom_C, subringToField.eq_1, RingHom.comp_apply]
    change parameterAwayToField hh (_ * _) = S.baseEmbedding p / S.tCoordinate ^ S.M
    rw [map_mul, map_pow, parameterAwayToField_invSelf, div_eq_mul_inv, inv_pow, parameterAwayToField.eq_1,
      IsLocalization.Away.lift_eq, awayToField_algebraMap, polynomialEmbed_rename]

lemma inv_embedding_mem_toFunctionFieldRange {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) : (S.baseEmbedding h)⁻¹ ∈ toFunctionFieldRange hh := by
  refine ⟨MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
    (IsLocalization.Away.invSelf (S := S.LocalizedParameterRing h)
      (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing))), ?_⟩
  rw [toFunctionField_C_algebraMap_localization]
  apply eq_inv_of_mul_eq_one_left
  rw [← S.polynomialEmbed_rename h, ← awayToField_algebraMap hh, ← map_mul, mul_comm,
    IsLocalization.Away.mul_invSelf, map_one]

theorem mem_affineChartAlgebra_iff {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (x : S.AmbientFunctionField) :
    x ∈ localizedAmbient (S := S) h ↔ ∃ z, toField hh z = x := by
  constructor
  · intro hx
    have hle : localizedAmbient (S := S) h ≤ toFunctionFieldRange hh := by
      unfold JetSetup.localizedAmbient SemistableReduction.BirationalAlgebra.away
      rw [Algebra.adjoin_le_iff]
      rintro y (hy | rfl)
      · exact initialAlgebra_le_toFunctionFieldRange hh hy
      · exact inv_embedding_mem_toFunctionFieldRange hh
    exact hle hx
  · rintro ⟨z, rfl⟩
    exact toField_mem_localizedAmbient hh z

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
