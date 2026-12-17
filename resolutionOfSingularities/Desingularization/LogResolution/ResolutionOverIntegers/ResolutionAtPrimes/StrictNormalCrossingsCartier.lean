import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StalkIdealCartier
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderPullback
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.LocalizationAtPrimePoints
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.StrictNormalCrossingsCartier

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

theorem stalkIdeal_radical {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    stalkIdeal I.radical x = (stalkIdeal I x).radical := by
  obtain ⟨U, hxU⟩ := X.exists_affineOpens_mem x
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := U.2.isLocalization_stalk ⟨x, hxU⟩
  rw [stalkIdeal_eq_map_germ _ x U hxU, stalkIdeal_eq_map_germ _ x U hxU,
    Scheme.IdealSheafData.radical_ideal]
  exact IsLocalization.map_radical (M := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
    (S := X.presheaf.stalk x) (I.ideal U)

theorem radical_vanishingIdeal {X : Scheme.{u}} (T : TopologicalSpace.Closeds X) :
    (Scheme.IdealSheafData.vanishingIdeal T).radical = Scheme.IdealSheafData.vanishingIdeal T := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  congr 1

theorem vanishingIdeal_preimage_eq_radical_comap {X Y : Scheme.{u}} (h : Y ⟶ X) (T : TopologicalSpace.Closeds X)
    (hc : IsClosed (h.base ⁻¹' (T : Set X))) :
    Scheme.IdealSheafData.vanishingIdeal ⟨h.base ⁻¹' T, hc⟩ =
      ((Scheme.IdealSheafData.vanishingIdeal T).comap h).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  congr 1
  ext1
  simp

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.StrictNormalCrossingsCartier
