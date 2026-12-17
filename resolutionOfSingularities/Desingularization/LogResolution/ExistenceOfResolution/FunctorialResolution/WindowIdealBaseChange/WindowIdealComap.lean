import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.AdmissibleConstants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.SmoothLinkInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.WindowIdealComap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isWindowIdeal_comap (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.WindowPointsDescend.{u} p) {s : ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T)
    (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f : X'.V ⟶ X.V) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' f) (J : X.V.IdealSheafData)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleWindowConstants T Θ X J) (K : X.V.IdealSheafData) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowIdeal T Θ X J K) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowIdeal T Θ X' (J.comap f) (K.comap f) := by
  have hsm : Smooth f := hf.1.1
  have hLN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isLocallyNoetherian_windowData X
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_comap_of_smooth f K hK.1, ?_, ?_⟩
  · intro y hy
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.support_comap] at hy
    rw [hf.1.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.support_comap]
    exact hK.2.1 hy
  · intro O _ _ _ Vp hAC hF χ' L' γ' hχ' tb' Jb' hJb' j' τb' hj' hc'
    obtain ⟨χ, L, γ, hχ, tb, Jb, hJb, j, τb, hj, hc, -, hN, hL⟩ :=
      hD s T hT Θ X X' f hf J hJ hA O Vp hAC hF χ' L' γ' hχ' tb' Jb' hJb' j' τb' hj' hc'
    rw [hN K, hK.2.2 O Vp hAC hF χ L γ hχ tb Jb hJb j τb hj hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tower_gauge_eq_of_isSmoothLink hT Θ Vp hL]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isClosedMap_spec_ringEquiv {R R' : Type u} [CommRing R] [CommRing R'] (e : R' ≃+* R) :
    IsClosedMap (Spec.map (CommRingCat.ofHom e.toRingHom)).base := by
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (RingEquiv.toCommRingCatIso e).isIso_hom
  exact (Spec.map (CommRingCat.ofHom e.toRingHom)).isClosedMap

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.windowColor_comap (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.WindowPointsDescend.{u} p) {s : ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T)
    (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f : X'.V ⟶ X.V) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' f) (J : X.V.IdealSheafData)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleWindowConstants T Θ X J) {W W' : Scheme.{u}} {ν : W ⟶ X.V} {ν' : W' ⟶ X'.V} {g : W' ⟶ W}
    (hsq : IsPullback g ν' ν f) (m : ℕ) (w' : W') (hw' : w' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour T Θ X' (J.comap f) ν' m) :
    g.base w' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour T Θ X J ν m := by
  obtain ⟨O, i1, i2, i3, Vp, hAC, hF, χ', L', γ', hχ', tb', Jb', hJb', j', τb', hj', hc', ⟨P', hP', hPc⟩,
    ρ', hρ', hcl⟩ := hw'
  obtain ⟨χ, L, γ, hχ, tb, Jb, hJb, j, τb, hj, hc, ⟨e, he⟩, -, hL⟩ :=
    hD s T hT Θ X X' f hf J hJ hA O Vp hAC hF χ' L' γ' hχ' tb' Jb' hJb' j' τb' hj' hc'
  refine ⟨O, i1, i2, i3, Vp, hAC, hF, χ, L, γ, hχ, tb, Jb, hJb, j, τb, hj, hc, ?_,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.color_eq_of_isSmoothLink hT hL.symm Θ.m m ⟨ρ', hρ', hcl⟩⟩
  let σ := Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq e).symm.toRingHom)
  have hid : σ ≫ Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq e).toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp
  refine ⟨σ ≫ P' ≫ g, ?_, fun x hx => ?_⟩
  · rw [Category.assoc, Category.assoc, hsq.w, ← Category.assoc P', hP', ← he, ← Category.assoc, hid,
      Category.id_comp]
  · have hx' : IsClosed ({σ.base x} : Set _) := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isClosedMap_spec_ringEquiv (Ideal.quotEquivOfEq e).symm _ hx
      rwa [Set.image_singleton] at this
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hPc _ hx']

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.WindowIdealComap
