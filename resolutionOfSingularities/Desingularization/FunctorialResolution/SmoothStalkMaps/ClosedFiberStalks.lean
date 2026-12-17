import Desingularization.FunctorialResolution.Ingredients.FlatDescentAndRegularity
import Desingularization.FunctorialResolution.SmoothFiberRegularity.RadicalPrimeImages
namespace Desingularization.FunctorialResolution.SmoothStalkMaps.ClosedFiberStalks
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

theorem _root_.Desingularization.FunctorialResolution.SmoothStalkMaps.isUnit_stalkSpecializes_iff_mem_basicOpen (X : Scheme.{u}) {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hxU : x ∈ U) (y : X)
    (hyU : y ∈ U) (h : y ⤳ x) (r s : Γ(X, U)) (hs : IsUnit (X.presheaf.germ U x hxU s))
    (a : X.presheaf.stalk x) (ha : a * X.presheaf.germ U x hxU s = X.presheaf.germ U x hxU r) :
    IsUnit (X.presheaf.stalkSpecializes h a) ↔ y ∈ X.basicOpen r := by
  have hsp : ∀ t, X.presheaf.stalkSpecializes h (X.presheaf.germ U x hxU t) = X.presheaf.germ U y hyU t :=
    fun t => by rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
  have e : X.presheaf.stalkSpecializes h a * X.presheaf.germ U y hyU s = X.presheaf.germ U y hyU r := by
    rw [← hsp, ← hsp, ← map_mul, ha]
  have hsu : IsUnit (X.presheaf.germ U y hyU s) := hsp s ▸ hs.map _
  rw [X.mem_basicOpen r y hyU, ← e]
  constructor
  · intro hu
    exact hu.mul hsu
  · intro hu
    exact isUnit_of_mul_isUnit_left hu

theorem _root_.Desingularization.FunctorialResolution.SmoothStalkMaps.isUnit_stalkSpecializes_iff (X : Scheme.{u}) (x : X) (p : Spec (X.presheaf.stalk x)) (h : X.fromSpecStalk x p ⤳ x)
    (a : X.presheaf.stalk x) : IsUnit (X.presheaf.stalkSpecializes h a) ↔ a ∉ p.asIdeal := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  have hyU : X.fromSpecStalk x p ∈ U := h.mem_open U.2 hxU
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl a
  have ha : a * X.presheaf.germ U x hxU s = X.presheaf.germ U x hxU r := by
    rw [← hrs]
    exact IsLocalization.mk'_spec _ r s
  have hs : IsUnit (X.presheaf.germ U x hxU s) :=
    IsLocalization.map_units (M := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl) _ s
  rw [_root_.Desingularization.FunctorialResolution.SmoothStalkMaps.isUnit_stalkSpecializes_iff_mem_basicOpen X hU x hxU _ hyU h r s hs a ha]
  have hy : X.fromSpecStalk x p = hU.fromSpec (PrimeSpectrum.comap (X.presheaf.germ U x hxU).hom p) := by
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
    rfl
  have h1 : X.fromSpecStalk x p ∈ X.basicOpen r ↔ (X.presheaf.germ U x hxU) r ∉ p.asIdeal := by
    rw [hy]
    change _ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen r ↔ _
    rw [hU.fromSpec_preimage_basicOpen]
    exact Iff.rfl
  rw [h1, ← ha]
  constructor
  · intro h2 h3
    exact h2 (p.asIdeal.mul_mem_right _ h3)
  · intro h2 h3
    rcases p.2.mem_or_mem h3 with h4 | h4
    · exact h2 h4
    · exact p.2.ne_top (p.asIdeal.eq_top_of_isUnit_mem h4 hs)

theorem _root_.Desingularization.FunctorialResolution.SmoothStalkMaps.of_smooth_local_chart {X W : Scheme.{u}} (f : W ⟶ X) [Smooth f] (w : W) (P : Prop)
    (k : ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Smooth R S]
      [Algebra R (X.presheaf.stalk (f w))] [Algebra S (W.presheaf.stalk w)] (p : Ideal R) [p.IsPrime]
      (Q : Ideal S) [Q.IsPrime] [IsLocalization.AtPrime (X.presheaf.stalk (f w)) p]
      [IsLocalization.AtPrime (W.presheaf.stalk w) Q],
      (f.stalkMap w).hom.comp (algebraMap R (X.presheaf.stalk (f w))) =
        (algebraMap S (W.presheaf.stalk w)).comp (algebraMap R S) →
      Q.comap (algebraMap R S) = p → P) : P := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f w)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hwV, hVU⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (show w ∈ f ⁻¹ᵁ U from hxU) (f ⁻¹ᵁ U).2
  have e : V ≤ f ⁻¹ᵁ U := hVU
  have hsm : (f.appLE U V e).hom.Smooth :=
    HasRingHomProperty.appLE (P := @Smooth) f inferInstance ⟨U, hU⟩ ⟨V, hV⟩ e
  let _ : Algebra Γ(X, U) Γ(W, V) := (f.appLE U V e).hom.toAlgebra
  have : Algebra.Smooth Γ(X, U) Γ(W, V) := hsm
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (f w)) := (X.presheaf.germ U (f w) hxU).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨f w, hxU⟩
  let _ : Algebra Γ(W, V) (W.presheaf.stalk w) := (W.presheaf.germ V w hwV).hom.toAlgebra
  have := hV.isLocalization_stalk ⟨w, hwV⟩
  have hφ : (f.stalkMap w).hom.comp (algebraMap Γ(X, U) (X.presheaf.stalk (f w))) =
      (algebraMap Γ(W, V) (W.presheaf.stalk w)).comp (algebraMap Γ(X, U) Γ(W, V)) := by
    ext r
    change f.stalkMap w (X.presheaf.germ U (f w) hxU r) = W.presheaf.germ V w hwV (f.appLE U V e r)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply,
      TopCat.Presheaf.germ_res_apply]
  refine k Γ(X, U) Γ(W, V) (hU.primeIdealOf ⟨f w, hxU⟩).asIdeal (hV.primeIdealOf ⟨w, hwV⟩).asIdeal hφ ?_
  ext r
  rw [Ideal.mem_comap, ← IsLocalization.AtPrime.to_map_mem_maximal_iff (W.presheaf.stalk w)
      (hV.primeIdealOf ⟨w, hwV⟩).asIdeal,
    ← IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk (f w))
      (hU.primeIdealOf ⟨f w, hxU⟩).asIdeal,
    ← RingHom.comp_apply, ← hφ, RingHom.comp_apply, IsLocalRing.mem_maximalIdeal,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]

theorem _root_.Desingularization.FunctorialResolution.SmoothStalkMaps.map_prime_stalk_isRadical {X W : Scheme.{u}} (f : W ⟶ X) [Smooth f] (w : W) :
    ∀ P : Ideal (X.presheaf.stalk (f w)), P.IsPrime → (P.map (f.stalkMap w).hom).IsRadical :=
  _root_.Desingularization.FunctorialResolution.SmoothStalkMaps.of_smooth_local_chart f w _ fun _ _ _ _ _ _ _ _ p _ Q _ _ _ hφ _ => _root_.Desingularization.FunctorialResolution.SmoothFiberRegularity.map_prime_isRadical p Q _ hφ

theorem _root_.Desingularization.FunctorialResolution.SmoothStalkMaps.isRegularLocalRing_stalk_closed_fiber (hRF : _root_.Desingularization.FunctorialResolution.Ingredients.RegularIffOfFlatWithRegularClosedFiber.{u}) {X W : Scheme.{u}} (f : W ⟶ X) [Smooth f] (w : W) :
    IsRegularLocalRing (W.presheaf.stalk w ⧸ (maximalIdeal (X.presheaf.stalk (f w))).map (f.stalkMap w).hom) :=
  _root_.Desingularization.FunctorialResolution.SmoothStalkMaps.of_smooth_local_chart f w _ fun _ _ _ _ _ _ _ _ p _ Q _ _ _ hφ hQp => _root_.Desingularization.FunctorialResolution.SmoothFiberRegularity.isRegularLocalRing_closed_fiber p Q _ hφ hRF hQp

end

end Desingularization.FunctorialResolution.SmoothStalkMaps.ClosedFiberStalks
