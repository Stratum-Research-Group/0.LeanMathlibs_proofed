import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.BlowupCompositionOfPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.IntegralClosureUnderRingMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntrinsicIdealBlowup
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntrinsicIdealBlowupSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.quasiCompact_and_quasiSeparated_of_isNormalizedBlowup {S X : Scheme.{u}} [IsLocallyNoetherian S] {π : X ⟶ S} {K : S.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K) : QuasiCompact π ∧ QuasiSeparated π := by
  obtain ⟨B, b, ν, hb, rfl, hfin, -⟩ := h
  have : IsProper b := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf (I := K) hb
  exact ⟨inferInstance, inferInstance⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ideal_comap_preimage_eq_map {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (L : S.IdealSheafData)
    (U : S.affineOpens) :
    (L.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩ = (L.ideal U).map (ν.app U.1).hom := by
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE L ν U ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩ le_rfl,
    Scheme.Hom.appLE_eq_app]

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntrinsicIdealBlowupSupplement
