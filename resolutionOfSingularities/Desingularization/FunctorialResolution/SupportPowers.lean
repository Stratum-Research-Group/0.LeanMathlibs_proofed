import Desingularization.FunctorialResolution.Ingredients.NormalizationSections
import Desingularization.FunctorialResolution.BlowupCompositionOfPowMul
import Desingularization.FunctorialResolution.GenericPoints.Specialization
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution

theorem comap_ideal_preimage_eq_map {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (L : S.IdealSheafData)
    (U : S.affineOpens) :
    (L.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩ = (L.ideal U).map (ν.app U.1).hom := by
  rw [L.comap_ideal_eq_map_appLE ν U ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩ le_rfl, Scheme.Hom.app_eq_appLE]

theorem support_pow_le {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ) : (I ^ n).support ≤ I.support := by
  induction n with
  | zero =>
    rw [pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
    exact bot_le
  | succ n ih =>
    rw [pow_succ, Scheme.IdealSheafData.support_mul]
    exact sup_le ih le_rfl

end Desingularization.FunctorialResolution
