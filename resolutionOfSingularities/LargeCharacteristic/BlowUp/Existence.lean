import LargeCharacteristic.BlowUp.Glue
import LargeCharacteristic.BlowUp.Properties

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic.BlowUp

theorem exists_isBlowUp_affineOpen {X : Scheme.{u}} (J : X.IdealSheafData) (U : X.affineOpens) :
    ∃ (W : Scheme.{u}) (π : W ⟶ (U : X.Opens).toScheme),
      IsBlowUp (J.comap (U : X.Opens).ι) π := by
  have h1 : (J.comap (U : X.Opens).ι).comap U.2.isoSpec.symm.hom = specIdealSheaf (J.ideal U) := by
    rw [Iso.symm_hom, ← Scheme.IdealSheafData.comap_comp]
    exact comap_fromSpec_eq_specIdealSheaf J U
  refine ⟨affineBlowUp (J.ideal U), affineBlowUpMap (J.ideal U) ≫ U.2.isoSpec.symm.hom, ?_⟩
  apply isBlowUp_comp_iso
  rw [h1]
  exact affineBlowUp_isBlowUp (J.ideal U)

theorem exists_isBlowUp {X : Scheme.{u}} (J : X.IdealSheafData) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X), IsBlowUp J π := by
  obtain ⟨W, π, hπ⟩ := exists_isBlowUp_restrict_affineOpens J (exists_isBlowUp_affineOpen J)
  exact ⟨W, π, isBlowUp_of_iSup_eq_top (fun U : X.affineOpens => (U : X.Opens))
    (iSup_affineOpens_eq_top X) hπ⟩

theorem exists_isBlowUp_isProper_isIso {X : Scheme.{u}} (J : X.IdealSheafData)
    (hJ : ∀ U : X.affineOpens, (J.ideal U).FG) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X),
      IsBlowUp J π ∧ IsProper π ∧ IsIso (π ∣_ J.support.compl) := by
  obtain ⟨W, π, hπ⟩ := exists_isBlowUp J
  exact ⟨W, π, hπ, isProper_of_isBlowUp hπ hJ, isIso_restrict_compl_support hπ⟩

end LargeCharacteristic.BlowUp
