import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.IsAdmissible.AdmissibleAtlases
import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalizedCharts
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
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

def polynomialEmbed : S.ParameterPolynomialRing →ₐ[k] S.AmbientFunctionField :=
  (IsScalarTower.toAlgHom k (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField).comp
    (MvPolynomial.rename (Sum.elim Sum.inl (fun _ => Sum.inr (Sum.inl ()))))

theorem polynomialEmbed_rename (h : MvPolynomial (Fin S.L) k) : S.polynomialEmbed (MvPolynomial.rename Sum.inl h) = S.baseEmbedding h := by
  simp only [polynomialEmbed, baseEmbedding, AlgHom.comp_apply, MvPolynomial.rename_rename]
  rfl

theorem polynomialEmbed_parameter : S.polynomialEmbed S.parameterVariable = S.tCoordinate := by
  simp only [polynomialEmbed, parameterVariable, AlgHom.comp_apply, MvPolynomial.rename_X]; rfl

theorem polynomialEmbed_mem_ambient (p : S.ParameterPolynomialRing) : S.polynomialEmbed p ∈ S.baseAlgebra := S.algebraMap_mem_ambient _

variable {S}

def awayToField {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) : S.LocalizedParameterRing h →+* S.AmbientFunctionField :=
  IsLocalization.Away.lift (MvPolynomial.rename Sum.inl h) (g := S.polynomialEmbed.toRingHom)
    (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, S.polynomialEmbed_rename]; exact hh.isUnit)

theorem awayToField_algebraMap {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (p : S.ParameterPolynomialRing) :
    awayToField hh (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p) = S.polynomialEmbed p :=
  IsLocalization.Away.lift_eq _ _ _

def parameterAwayToField {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) :
    Localization.Away (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable) →+* S.AmbientFunctionField :=
  IsLocalization.Away.lift (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable) (g := awayToField hh)
    (by rw [awayToField_algebraMap, S.polynomialEmbed_parameter]; exact (S.parameter_ne_zero).isUnit)

def subringToField {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) : S.chartDilatation h →+* S.AmbientFunctionField :=
  (parameterAwayToField hh).comp (S.chartDilatation h).val.toRingHom

def toField {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) : S.DilatationPolynomialRing h →+* S.AmbientFunctionField :=
  MvPolynomial.eval₂Hom (subringToField hh) (fun j => S.ambientCoordinate (Sum.inr (Sum.inr j)))

theorem toField_parameter {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) : toField hh (S.chartParameter h) = S.tCoordinate := by
  simp only [toField, chartParameter, MvPolynomial.eval₂Hom_C, subringToField, RingHom.comp_apply]
  change parameterAwayToField hh (algebraMap (S.LocalizedParameterRing h) _ (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) = S.tCoordinate
  rw [parameterAwayToField, IsLocalization.Away.lift_eq, awayToField_algebraMap, S.polynomialEmbed_parameter]

abbrev localizedAmbient (h : MvPolynomial (Fin S.L) k) : Subalgebra k S.AmbientFunctionField := Desingularization.SemistableReduction.BirationalAlgebra.away S.baseAlgebra (S.baseEmbedding h)

theorem embed_mem_ambient (h : MvPolynomial (Fin S.L) k) : S.baseEmbedding h ∈ S.baseAlgebra := by
  rw [← S.polynomialEmbed_rename]; exact S.polynomialEmbed_mem_ambient _

theorem inv_embed_pow_mem_localizedAmbient (h : MvPolynomial (Fin S.L) k) (n : ℕ) : (S.baseEmbedding h ^ n)⁻¹ ∈ localizedAmbient (S := S) h := by
  rw [← inv_pow]
  exact pow_mem (show (S.baseEmbedding h)⁻¹ ∈ localizedAmbient (S := S) h from Algebra.subset_adjoin (Set.mem_union_right _ rfl)) n

theorem ambient_le_localizedAmbient (h : MvPolynomial (Fin S.L) k) : S.baseAlgebra ≤ localizedAmbient (S := S) h :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem awayToField_mem_localizedAmbient {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (r : S.LocalizedParameterRing h) : awayToField hh r ∈ localizedAmbient (S := S) h := by
  obtain ⟨⟨p, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)) r
  obtain ⟨n, hn⟩ := y.2
  have e := congrArg (awayToField hh) (IsLocalization.mk'_spec (S.LocalizedParameterRing h) p y)
  rw [map_mul, awayToField_algebraMap, awayToField_algebraMap, ← hn, map_pow, S.polynomialEmbed_rename] at e
  rw [show awayToField hh (IsLocalization.mk' (S.LocalizedParameterRing h) p y) = S.polynomialEmbed p * (S.baseEmbedding h ^ n)⁻¹ by
    rw [← e, mul_inv_cancel_right₀ (pow_ne_zero _ hh)]]
  exact mul_mem (ambient_le_localizedAmbient _ (S.polynomialEmbed_mem_ambient p)) (inv_embed_pow_mem_localizedAmbient _ n)

theorem embed_div_parameter_pow_mem_ambient (p : MvPolynomial (Fin S.L) k) (hp : p ∈ S.quotientIdealI) : S.baseEmbedding p * (S.tCoordinate ^ S.M)⁻¹ ∈ S.baseAlgebra := by
  have hs : Submodule.span _ (S.baseIdealGenerators : Set _) = S.quotientIdealI := Classical.choose_spec (IsNoetherian.noetherian S.quotientIdealI)
  rw [← hs] at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rw [← div_eq_mul_inv]; exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul, mul_assoc]; exact mul_mem (S.algebraMap_mem_ambient _) hx

theorem polynomialEmbed_div_parameter_pow_mem_ambient (y : S.ParameterPolynomialRing) (hy : y ∈ Ideal.map (MvPolynomial.rename Sum.inl) S.quotientIdealI) :
    S.polynomialEmbed y * (S.tCoordinate ^ S.M)⁻¹ ∈ S.baseAlgebra := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    rw [S.polynomialEmbed_rename]; exact S.embed_div_parameter_pow_mem_ambient p hp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul, mul_assoc]; exact mul_mem (S.polynomialEmbed_mem_ambient a) hx

theorem awayToField_div_parameter_pow_mem {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (w : S.LocalizedParameterRing h) (hw : w ∈ S.dilatationCenter h) :
    awayToField hh w * (S.tCoordinate ^ S.M)⁻¹ ∈ localizedAmbient (S := S) h := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hg
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    rw [awayToField_algebraMap, map_add, add_mul]
    refine add_mem (ambient_le_localizedAmbient _ (S.polynomialEmbed_div_parameter_pow_mem_ambient y hy)) (ambient_le_localizedAmbient _ ?_)
    rw [map_mul, map_pow, S.polynomialEmbed_parameter, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ S.parameter_ne_zero), mul_one]
    exact S.polynomialEmbed_mem_ambient a
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul, mul_assoc]; exact mul_mem (awayToField_mem_localizedAmbient hh a) hx

theorem parameterAwayToField_invSelf {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) :
    parameterAwayToField hh (IsLocalization.Away.invSelf (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) = S.tCoordinate⁻¹ := by
  have e := congrArg (parameterAwayToField hh) (IsLocalization.Away.mul_invSelf (S := Localization.Away
    (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable))
  rw [map_mul, map_one, parameterAwayToField, IsLocalization.Away.lift_eq, awayToField_algebraMap, S.polynomialEmbed_parameter] at e
  exact eq_inv_of_mul_eq_one_right e

theorem subringToField_mem_localizedAmbient {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (z : S.chartDilatation h) : subringToField hh z ∈ localizedAmbient (S := S) h := by
  obtain ⟨z, hz⟩ := z
  change parameterAwayToField hh z ∈ localizedAmbient (S := S) h
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [map_mul, map_pow, parameterAwayToField_invSelf, parameterAwayToField, IsLocalization.Away.lift_eq, inv_pow]
    exact awayToField_div_parameter_pow_mem hh w hw
  | algebraMap r =>
    rw [parameterAwayToField, IsLocalization.Away.lift_eq]; exact awayToField_mem_localizedAmbient hh r
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem toField_mem_localizedAmbient {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (z : S.DilatationPolynomialRing h) : toField hh z ∈ localizedAmbient (S := S) h := by
  induction z using MvPolynomial.induction_on with
  | C c => rw [toField, MvPolynomial.eval₂Hom_C]; exact subringToField_mem_localizedAmbient hh c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul]; refine mul_mem hp ?_
    rw [toField, MvPolynomial.eval₂Hom_X']
    exact ambient_le_localizedAmbient _ (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩))

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
