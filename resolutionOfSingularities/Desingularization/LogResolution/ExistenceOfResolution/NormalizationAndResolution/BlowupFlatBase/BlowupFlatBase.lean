import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.BlowupFlatBase.BlowupFlatBase
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.BlowupFlatBase.instFlatSpecMapLocalizationAtPrime (p : ℕ) [Fact p.Prime] : Flat (Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.intToLocalizationAtPrime.{u} p)) := by
  rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom]
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p))

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.BlowupFlatBase.instFlatBaseChangeToLocalizationAtPrime {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) (p : ℕ) [Fact p.Prime] :
    Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) := by
  dsimp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime]; infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.BlowupFlatBase.isBlowup_iso_comp {X X' W : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf π I) (e : W ≅ X') : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (e.hom ≫ π) I := by
  refine ⟨?_, fun V g hg => ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.isLocallyGeneratedByNonZeroDivisor_comap_of_flat h.1 e.hom
  · obtain ⟨k, hk, hk'⟩ := h.2 V g hg
    refine ⟨k ≫ e.inv, by simpa using hk, fun m hm => ?_⟩
    have : m ≫ e.hom = k := hk' _ (by simpa using hm)
    rw [← this]; simp

end

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.BlowupFlatBase.BlowupFlatBase
