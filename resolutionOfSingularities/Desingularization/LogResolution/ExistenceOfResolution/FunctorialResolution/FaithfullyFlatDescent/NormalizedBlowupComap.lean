import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.BlowupDescent
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.NormalizedBlowupComap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isIso_stalkMap_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)]
    (x : X) (hx : f.base x ∈ U) : IsIso (f.stalkMap x) := by
  have : IsOpenImmersion (f ∣_ U) := inferInstance
  have h : IsIso ((f ∣_ U).stalkMap (⟨x, hx⟩ : f ⁻¹ᵁ U)) := inferInstance
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap f U ⟨x, hx⟩)).mp h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isLocallyPrincipal_comap_of_isNormalizedBlowup {S W : Scheme.{u}} {π : W ⟶ S} {J : S.IdealSheafData} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π J) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap π) := by
  obtain ⟨B, b, ν, hb, hνb, hfin, hW, U, -, hUi, hUd'⟩ := hN
  have : IsFinite ν := hfin
  have : ∀ w : W, _root_.IsReduced (W.presheaf.stalk w) := fun w => by
    have := (hW w).1
    infer_instance
  have : IsReduced W := isReduced_of_isReduced_stalk W
  subst hνb
  rw [Scheme.IdealSheafData.comap_comp]
  intro w
  obtain ⟨V0, f0, hw0, hf0, hV0⟩ := hb.1 (ν w)
  have hVa : IsAffineOpen (ν ⁻¹ᵁ V0.1) := V0.2.preimage ν
  refine ⟨⟨ν ⁻¹ᵁ V0.1, hVa⟩, (ν.appLE V0.1 (ν ⁻¹ᵁ V0.1) le_rfl).hom f0, hw0, ?_, ?_⟩
  · suffices key : ∀ t, t * (ν.appLE V0.1 (ν ⁻¹ᵁ V0.1) le_rfl).hom f0 = 0 → t = 0 from
      mem_nonZeroDivisors_iff.2 ⟨fun t ht => key t (by rwa [mul_comm] at ht), key⟩
    intro t ht
    by_contra htne
    have hne : ((W.basicOpen t : W.Opens) : Set W).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro he
      apply htne
      rw [← basicOpen_eq_bot_iff]
      exact SetLike.coe_injective he
    obtain ⟨w1, hw1t, hw1U⟩ := hUd'.inter_open_nonempty _ (W.basicOpen t).isOpen hne
    have hw1V : w1 ∈ ν ⁻¹ᵁ V0.1 := W.basicOpen_le t hw1t
    have hw1V' : ν w1 ∈ (V0 : B.Opens) := hw1V
    have hiso := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isIso_stalkMap_of_isIso_restrict ν U w1 hw1U
    have hunit : IsUnit (W.presheaf.germ _ w1 hw1V t) := (W.mem_basicOpen t w1 hw1V).1 hw1t
    have h2 : W.presheaf.germ _ w1 hw1V ((ν.appLE V0.1 (ν ⁻¹ᵁ V0.1) le_rfl).hom f0) = 0 := by
      have h1 : W.presheaf.germ _ w1 hw1V t *
          W.presheaf.germ _ w1 hw1V ((ν.appLE V0.1 (ν ⁻¹ᵁ V0.1) le_rfl).hom f0) = 0 := by
        rw [← map_mul, ht, map_zero]
      exact hunit.mul_right_eq_zero.1 h1
    have h3 : ν.stalkMap w1 (B.presheaf.germ V0.1 (ν w1) hw1V' f0) = 0 := by
      rw [Scheme.Hom.germ_stalkMap_apply, ← h2, Scheme.Hom.appLE_eq_app]
    have h4 : B.presheaf.germ V0.1 (ν w1) hw1V' f0 = 0 := by
      have hinj : Function.Injective (ν.stalkMap w1).hom :=
        (ConcreteCategory.bijective_of_isIso (ν.stalkMap w1)).1
      exact hinj (by rw [h3, map_zero])
    let _ : Algebra Γ(B, V0.1) (B.presheaf.stalk (ν w1)) :=
      (B.presheaf.germ V0.1 (ν w1) hw1V').hom.toAlgebra
    have := V0.2.isLocalization_stalk ⟨ν w1, hw1V'⟩
    have hnz := IsLocalization.nonZeroDivisors_le_comap
      (V0.2.primeIdealOf ⟨ν w1, hw1V'⟩).asIdeal.primeCompl (B.presheaf.stalk (ν w1)) hf0
    exact nonZeroDivisors.ne_zero hnz h4
  · rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ ν V0 ⟨ν ⁻¹ᵁ V0.1, hVa⟩ le_rfl, hV0,
      Ideal.map_span, Set.image_singleton]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.NormalizedBlowupComap
