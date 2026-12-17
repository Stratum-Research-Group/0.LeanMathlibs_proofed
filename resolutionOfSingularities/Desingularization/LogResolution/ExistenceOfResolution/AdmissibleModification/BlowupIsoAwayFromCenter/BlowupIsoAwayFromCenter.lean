import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BlowupRestrictOpens
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.QuasiProjectiveModification
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BlowupIsoAwayFromCenter.BlowupIsoAwayFromCenter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BlowupIsoAwayFromCenter.isLocallyGeneratedByNonZeroDivisor_top (X : Scheme.{u}) :
    _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, 1, hx, one_mem _, by rw [Ideal.span_singleton_one]; rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BlowupIsoAwayFromCenter.isIso_of_isBlowupAlong_top {X X' : Scheme.{u}} {b : X' ⟶ X}
    (hb : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b (⊤ : X.IdealSheafData)) : IsIso b := by
  obtain ⟨-, hu⟩ := hb
  obtain ⟨h, hh, -⟩ := hu X (𝟙 X) (by
    rw [Scheme.IdealSheafData.comap_top]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BlowupIsoAwayFromCenter.isLocallyGeneratedByNonZeroDivisor_top X)
  obtain ⟨k, -, hk⟩ := hu X' b (by
    rw [Scheme.IdealSheafData.comap_top]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BlowupIsoAwayFromCenter.isLocallyGeneratedByNonZeroDivisor_top X')
  have e1 : b ≫ h = k := hk _ (show (b ≫ h) ≫ b = b by rw [Category.assoc, hh, Category.comp_id])
  have e2 : 𝟙 X' = k := hk _ (Category.id_comp b)
  exact ⟨h, e1.trans e2.symm, hh⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BlowupIsoAwayFromCenter.isIso_restrict_of_disjoint_support {X X' : Scheme.{u}} {b : X' ⟶ X} {J : X.IdealSheafData}
    (hb : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b J) (V : X.Opens) (hV : ∀ x ∈ V, x ∉ J.support) :
    IsIso (b ∣_ V) := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.isBlowup_restrict_opens b J V hb
  have h2 : J.comap V.ι = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    ext y
    simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
      Set.mem_preimage, TopologicalSpace.Closeds.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact hV _ y.2
  rw [h2] at h1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BlowupIsoAwayFromCenter.isIso_of_isBlowupAlong_top h1

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BlowupIsoAwayFromCenter.BlowupIsoAwayFromCenter
