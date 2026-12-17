import Desingularization.FunctorialResolution.Composition.DensityUnderComposition
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.PushforwardAlgebra
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafData
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.PushforwardSheaves
open AlgebraicGeometry CategoryTheory

universe u

section

private lemma subsingleton_sections_of_isEmpty {N : Scheme.{u}} (V : N.Opens) (h : ¬ Nonempty V) : Subsingleton Γ(N, V) := by
  have hV : V = ⊥ := by
    ext x
    simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact h ⟨⟨x, hx⟩⟩
  exact CommRingCat.subsingleton_of_isTerminal (N.sheaf.isTerminalOfEqEmpty hV)

private lemma traceIdeal_map_basicOpen {N : Scheme.{u}} [IsIntegral N] [IsLocallyNoetherian N] (V : N.affineOpens)
    (g : Γ(N, V.1)) (J : Ideal Γ(N, V.1)) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (J.map (N.presheaf.map (homOfLE (N.basicOpen_le g)).op).hom) =
      (_root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal J).map (N.presheaf.map (homOfLE (N.basicOpen_le g)).op).hom := by
  by_cases hne : Nonempty V.1
  · have : IsDomain Γ(N, V.1) := IsIntegral.component_integral _
    have : IsNoetherianRing Γ(N, V.1) := IsLocallyNoetherian.component_noetherian V
    have : IsLocalization.Away g Γ(N, N.basicOpen g) := V.2.isLocalization_basicOpen g
    exact _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceIdeal_map_localization_away (C := Γ(N, N.basicOpen g)) g J
  · have := subsingleton_sections_of_isEmpty V.1 hne
    have : Subsingleton Γ(N, N.basicOpen g) := by
      refine subsingleton_of_zero_eq_one ?_
      have h01 : (0 : Γ(N, V.1)) = 1 := Subsingleton.elim _ _
      have h := congrArg (N.presheaf.map (homOfLE (N.basicOpen_le g)).op).hom h01
      rwa [map_zero, map_one] at h
    exact _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceIdeal_map_of_subsingleton _ _

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceCenterSheaf {X N : Scheme.{u}} [IsIntegral N] [IsLocallyNoetherian N] (π : N ⟶ X) {r : ℕ}
    (IS : Ideal Γ(X, ⊤)) (ID : Fin r → Ideal Γ(X, ⊤)) (I : Ideal Γ(X, ⊤)) : N.IdealSheafData where
  ideal V := _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceProductCenterAlong (π.appLE ⊤ V.1 (le_top.trans_eq (Scheme.Hom.preimage_top π).symm)).hom IS ID I
  map_ideal_basicOpen V g := by
    rw [← _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceProductCenterAlong_comp _ _ (traceIdeal_map_basicOpen V g)]
    congr 1
    rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_map]
    rfl

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.map_traceCenterSheaf_chart {X N : Scheme.{u}} [IsIntegral N] [IsLocallyNoetherian N] (π : N ⟶ X) {r : ℕ}
    (IS : Ideal Γ(X, ⊤)) (ID : Fin r → Ideal Γ(X, ⊤)) (I : Ideal Γ(X, ⊤)) (V : N.Opens) (hV : IsAffineOpen V)
    {B : Type u} [CommRing B] (Φ : Γ(N, V) ≃+* B) (g : Γ(X, ⊤) →+* B)
    (hc : (Φ : Γ(N, V) →+* B).comp (π.appLE ⊤ V (le_top.trans_eq (Scheme.Hom.preimage_top π).symm)).hom = g) :
    ((_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceCenterSheaf π IS ID I).ideal ⟨V, hV⟩).map (Φ : Γ(N, V) →+* B) = _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceProductCenterAlong g IS ID I := by
  show (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceProductCenterAlong _ IS ID I).map _ = _
  rw [← hc, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceProductCenterAlong_comp _ _ (fun J => _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceIdeal_map_ringEquiv Φ J)]

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.isIntegral_of_normalizedBlowup {X N : Scheme.{u}} [IsIntegral X] (π : N ⟶ X) (𝔞 : X.IdealSheafData)
    (hnd : IsNowhereDense (𝔞.support : Set X)) (h : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π 𝔞) : IsIntegral N := by
  have hN : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalScheme N := h.elim fun _ h1 => h1.elim fun _ h2 => h2.elim fun _ h3 => h3.2.2.2.1
  obtain ⟨V, hiso, hVd, hpre, -⟩ :=
    _root_.Desingularization.FunctorialResolution.Composition.exists_dense_isIso_open_of_isNormalizedBlowup h (_root_.Desingularization.FunctorialResolution.Composition.dense_compl_support_of_isNowhereDense 𝔞 hnd)
  have : Nonempty V := hVd.nonempty.to_subtype
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have : IsIntegral (π ⁻¹ᵁ V).toScheme := IsIntegral.of_isIso (inv (π ∣_ V))
  have hirr : IsIrreducible ((π ⁻¹ᵁ V : N.Opens) : Set N) := by
    have h1 := (IrreducibleSpace.isIrreducible_univ (π ⁻¹ᵁ V).toScheme).image (π ⁻¹ᵁ V).ι
      (π ⁻¹ᵁ V).ι.continuous.continuousOn
    rwa [Set.image_univ, Scheme.Opens.range_ι] at h1
  have : IrreducibleSpace N := by
    rw [irreducibleSpace_def]
    have h1 := hirr.closure
    rwa [hpre.closure_eq] at h1
  have : ∀ x : N, _root_.IsReduced (N.presheaf.stalk x) := fun x => by
    have := (hN x).1
    infer_instance
  have : IsReduced N := isReduced_of_isReduced_stalk N
  exact isIntegral_of_irreducibleSpace_of_isReduced N

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.PushforwardSheaves
