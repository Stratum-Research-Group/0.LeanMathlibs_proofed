import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.Definitions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.OpenImmersionStalks
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.isGoodAtPoint_of_isOpenImmersion {X Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g] {ι : Type} (B : ι → Set X) (y : Y)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt X B (g.base y)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt Y (fun n => g.base ⁻¹' B n) y := by
  obtain ⟨hreg, m, z, hspan, hdim, σ, hσi, hσ⟩ := h
  let e : X.presheaf.stalk (g.base y) ≃+* Y.presheaf.stalk y :=
    (asIso (g.stalkMap y)).commRingCatIsoToRingEquiv
  have he : ∀ a, e a = (g.stalkMap y).hom a := fun _ => rfl
  have := hreg
  refine ⟨IsRegularLocalRing.of_ringEquiv e, m, fun i => e (z i), ?_, ?_, ?_⟩
  · have : IsLocalRing (Y.presheaf.stalk y) := e.isLocalRing
    have h1 : Set.range (fun i => e (z i)) =
        (e : X.presheaf.stalk (g.base y) →+* Y.presheaf.stalk y) '' Set.range z := by
      ext t; simp
    rw [h1, ← Ideal.map_span, hspan]
    exact IsLocalRing.map_ringEquiv_maximalIdeal e
  · rw [← hdim]; exact (ringKrullDim_eq_of_ringEquiv e).symm
  · refine ⟨fun n => σ ⟨n.1, n.2⟩, fun a b hab => ?_, fun n x' hx' => ?_⟩
    · have := hσi hab
      exact Subtype.ext (congrArg Subtype.val this)
    · have key := hσ ⟨n.1, n.2⟩ (g.base x') (g.base.hom.map_specializes hx')
      let e' : X.presheaf.stalk (g.base x') ≃+* Y.presheaf.stalk x' :=
        (asIso (g.stalkMap x')).commRingCatIsoToRingEquiv
      have hc : Y.presheaf.stalkSpecializes hx' (e (z (σ ⟨n.1, n.2⟩))) =
          e' (X.presheaf.stalkSpecializes (g.base.hom.map_specializes hx') (z (σ ⟨n.1, n.2⟩))) := by
        rw [he]
        exact (Scheme.Hom.stalkSpecializes_stalkMap_apply g x' y hx' _).symm
      show g.base x' ∈ B n.1 ↔ _
      rw [key, hc]
      exact not_congr (MulEquiv.isUnit_map e'.toMulEquiv).symm

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.stalkEquivOfOpenImmersion {X Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g] (y : Y) :
    X.presheaf.stalk (g.base y) ≃+* Y.presheaf.stalk y :=
  (asIso (g.stalkMap y)).commRingCatIsoToRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.stalkEquivOfOpenImmersion_apply {X Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g] (y : Y) (a) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.stalkEquivOfOpenImmersion g y a = (g.stalkMap y).hom a := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.OpenImmersionStalks
