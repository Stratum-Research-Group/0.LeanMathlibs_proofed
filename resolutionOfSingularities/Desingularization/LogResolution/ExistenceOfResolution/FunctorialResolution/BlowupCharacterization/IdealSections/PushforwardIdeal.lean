import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.Multiplicativity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.PushforwardIdeal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {W : Scheme.{u}} {R : Type u} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.appLE_top_eq_app_top (ρ : W ⟶ Spec (CommRingCat.of R)) (e : (⊤ : W.Opens) ≤ ρ ⁻¹ᵁ ⊤) :
    ρ.appLE ⊤ ⊤ e = ρ.appTop := by
  show _ = ρ.app ⊤
  rw [Scheme.Hom.app_eq_appLE]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.specSectionHom_top_apply (ρ : W ⟶ Spec (CommRingCat.of R)) (r : R) :
    _root_.Desingularization.Blowup.sectionsRingHom ρ ⊤ r = ρ.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) := by
  unfold _root_.Desingularization.Blowup.sectionsRingHom
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.appLE_top_eq_app_top]
  rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.pushforwardIdeal (ρ : W ⟶ Spec (CommRingCat.of R)) (I : W.IdealSheafData) : Ideal R :=
  RingHom.ker (((I.subschemeι ≫ ρ).app ⊤).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.mem_pushforwardIdeal_iff (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SubschemeRestrictionKernelEqIdealSections.{u}) (ρ : W ⟶ Spec (CommRingCat.of R)) (I : W.IdealSheafData) (r : R) :
    r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.pushforwardIdeal ρ I ↔ _root_.Desingularization.Blowup.sectionsRingHom ρ ⊤ r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I ⊤ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.specSectionHom_top_apply, ← hK W I ⊤]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.pushforwardIdeal
  rw [RingHom.mem_ker, RingHom.comp_apply, Scheme.Hom.comp_app]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.map_eq_specIdealSheaf_pushforwardIdeal (ρ : W ⟶ Spec (CommRingCat.of R)) [QuasiCompact ρ] (I : W.IdealSheafData) :
    I.map ρ = _root_.Desingularization.Blowup.specIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.pushforwardIdeal ρ I) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [_root_.Desingularization.Blowup.specIdealSheaf_ideal_top, Scheme.IdealSheafData.map, Scheme.Hom.ker_apply]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.pushforwardIdeal
  rw [← RingHom.comap_ker, Ideal.map_comap_of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.PushforwardIdeal
