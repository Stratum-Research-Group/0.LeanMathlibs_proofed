import Desingularization.FunctorialResolution.LocalizationSpreading.UniformMultipliers
namespace Desingularization.FunctorialResolution.CartierIdealsNearPoint.PrincipalNeighborhoods
open AlgebraicGeometry CategoryTheory Opposite
open scoped nonZeroDivisors

universe u

section

theorem _root_.Desingularization.FunctorialResolution.CartierIdealsNearPoint.germ_mem_nonZeroDivisors {X : Scheme.{u}} (V : X.affineOpens) (x : X) (hx : x ∈ V.1) (f : Γ(X, V.1))
    (hf : f ∈ Γ(X, V.1)⁰) : X.presheaf.germ V.1 x hx f ∈ (X.presheaf.stalk x)⁰ := by
  let _ : Algebra Γ(X, V.1) (X.presheaf.stalk x) := (X.presheaf.germ V.1 x hx).hom.toAlgebra
  have := V.2.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.nonZeroDivisors_le_comap (V.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) hf

theorem _root_.Desingularization.FunctorialResolution.CartierIdealsNearPoint.ideal_affineBasicOpen_eq_span_singleton {X : Scheme.{u}} (I : X.IdealSheafData) (V : X.affineOpens) (f : Γ(X, V.1))
    (hf : f ∈ Γ(X, V.1)⁰) (hI : I.ideal V = Ideal.span {f}) (r : Γ(X, V.1)) :
    I.ideal (X.affineBasicOpen r) = Ideal.span {X.presheaf.map (homOfLE (X.basicOpen_le r)).op f} ∧
      X.presheaf.map (homOfLE (X.basicOpen_le r)).op f ∈ Γ(X, X.basicOpen r)⁰ := by
  refine ⟨?_, ?_⟩
  · rw [← I.map_ideal_basicOpen, hI, Ideal.map_span, Set.image_singleton]
  · have := V.2.isLocalization_basicOpen r
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r) Γ(X, X.basicOpen r) hf

theorem _root_.Desingularization.FunctorialResolution.CartierIdealsNearPoint.exists_affine_nbhd_principal_of_stalk {X : Scheme.{u}} [IsLocallyNoetherian X] (I : X.IdealSheafData) (U : X.affineOpens)
    (x : X) (hx : x ∈ U.1) (g : X.presheaf.stalk x) (hg : g ∈ (X.presheaf.stalk x)⁰)
    (h : (I.ideal U).map (X.presheaf.germ U.1 x hx).hom = Ideal.span {g}) :
    ∃ (V : X.affineOpens) (f : Γ(X, V.1)), x ∈ V.1 ∧ f ∈ Γ(X, V.1)⁰ ∧ I.ideal V = Ideal.span {f} := by
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hx).hom.toAlgebra
  have := U.2.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨s, hs, j, H⟩ := _root_.Desingularization.FunctorialResolution.LocalizationSpreading.exists_away_span_singleton_of_localization (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) (I.ideal U) g hg h
  have := U.2.isLocalization_basicOpen s
  obtain ⟨H1, H2⟩ := H Γ(X, X.basicOpen s)
  refine ⟨X.affineBasicOpen s,
    (show Γ(X, X.basicOpen s) from algebraMap Γ(X, U.1) Γ(X, X.basicOpen s) j), ?_, H2, ?_⟩
  · change x ∈ X.basicOpen s
    rw [X.mem_basicOpen s x hx]
    exact IsLocalization.map_units (M := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
      (X.presheaf.stalk x) ⟨s, hs⟩
  · rw [← I.map_ideal_basicOpen U s]
    exact H1

theorem _root_.Desingularization.FunctorialResolution.CartierIdealsNearPoint.exists_generization_lift_of_isIso_stalkMap {X W : Scheme.{u}} (f : W ⟶ X) (w : W) [IsIso (f.stalkMap w)] (y : X) (hy : y ⤳ f w) :
    ∃ x : W, x ⤳ w ∧ f x = y := by
  have hr : y ∈ Set.range (X.fromSpecStalk (f w)) := by
    rw [Scheme.range_fromSpecStalk]; exact hy
  obtain ⟨q, rfl⟩ := hr
  obtain ⟨p, hp⟩ := (Spec.map (f.stalkMap w)).surjective q
  refine ⟨W.fromSpecStalk w p, ?_, ?_⟩
  · have : W.fromSpecStalk w p ∈ Set.range (W.fromSpecStalk w) := ⟨p, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at this
  · have e := Scheme.SpecMap_stalkMap_fromSpecStalk f (x := w)
    rw [← hp]
    exact (Scheme.Hom.comp_apply _ _ p).symm.trans
      ((congrArg (fun φ : Spec (W.presheaf.stalk w) ⟶ X => φ p) e).symm.trans
        (Scheme.Hom.comp_apply _ _ p))

end

end Desingularization.FunctorialResolution.CartierIdealsNearPoint.PrincipalNeighborhoods
