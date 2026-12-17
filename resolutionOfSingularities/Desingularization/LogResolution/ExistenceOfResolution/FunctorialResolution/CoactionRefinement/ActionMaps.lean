import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.TwistCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.Translations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ActionMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.eval₂_comp_mapRingHom {R R' S : Type u} [CommRing R] [CommRing R'] [CommRing S] (f : R' →+* S) (h : R →+* R')
    (γ : Sˣ) : (LaurentPolynomial.eval₂ f γ).comp (AddMonoidAlgebra.mapRingHom ℤ h) =
      LaurentPolynomial.eval₂ (f.comp h) γ := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro b
    rw [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.eval₂_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.eval₂_single]; rfl
  · intro n
    rw [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.eval₂_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.eval₂_single]; rfl

variable {X : Scheme.{u}}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (V : X.affineOpens) (g : Γ(X, V.1)) :
    Γ(X, V.1) →+* LaurentPolynomial Γ(X, X.basicOpen g) :=
  (AddMonoidAlgebra.mapRingHom ℤ (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom).comp (c.coaction V)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.fromSpec_mem_basicOpen_iff (V : X.affineOpens) (f : Γ(X, V.1)) (P : PrimeSpectrum Γ(X, V.1)) :
    V.2.fromSpec P ∈ X.basicOpen f ↔ f ∉ P.asIdeal := by
  have e := V.2.fromSpec_preimage_basicOpen f
  have key : P ∈ V.2.fromSpec ⁻¹ᵁ X.basicOpen f ↔ P ∈ (PrimeSpectrum.basicOpen f : Set _) := by
    rw [e]; rfl
  exact key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.stable_of_local (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (V : X.affineOpens) (hV : V ∈ c.charts) (S : X.Opens)
    (H : ∀ y ∈ V.1, y ∈ S → ∃ g : Γ(X, V.1), y ∈ X.basicOpen g ∧
      ∀ z : Spec (CommRingCat.of (LaurentPolynomial Γ(X, X.basicOpen g))),
        V.2.fromSpec (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap c V g)) z) ∈ S)
    (y : X) (hyV : y ∈ V.1) (hyS : y ∈ S) :
    ∃ (f : Γ(X, V.1)) (l : ℤ), c.coaction V f = AddMonoidAlgebra.single l f ∧ y ∈ X.basicOpen f ∧ X.basicOpen f ≤ S := by
  let 𝒮 : Set (PrimeSpectrum Γ(X, V.1)) := {P | V.2.fromSpec P ∈ S}
  have hopen : IsOpen 𝒮 := (V.2.fromSpec ⁻¹ᵁ S).isOpen
  have htr : ∀ P ∈ 𝒮, ∀ (K : Type u) [Field K] (x : Γ(X, V.1) →+* K), RingHom.ker x = P.asIdeal → ∀ γ : Kˣ,
      ∀ Q : PrimeSpectrum Γ(X, V.1), Q.asIdeal = RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate (c.coaction V) x γ) → Q ∈ 𝒮 := by
    intro P hP K _ x hx γ Q hQ
    have hPV : V.2.fromSpec P ∈ V.1 := by
      have h := Set.mem_range_self (f := V.2.fromSpec) P
      rw [V.2.range_fromSpec] at h; exact h
    obtain ⟨g, hg, hgS⟩ := H _ hPV hP
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.fromSpec_mem_basicOpen_iff] at hg
    have hxg : IsUnit (x g) := by
      refine isUnit_iff_ne_zero.mpr fun h0 => hg ?_
      rw [← hx, RingHom.mem_ker]; exact h0
    have := V.2.isLocalization_basicOpen g
    let xt : Γ(X, X.basicOpen g) →+* K := IsLocalization.Away.lift g hxg
    have hxt : xt.comp (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom = x :=
      IsLocalization.lift_comp _
    let χ : LaurentPolynomial Γ(X, X.basicOpen g) →+* K := LaurentPolynomial.eval₂ xt γ
    let z : PrimeSpectrum (LaurentPolynomial Γ(X, X.basicOpen g)) := ⟨RingHom.ker χ, RingHom.ker_isPrime _⟩
    have hz := hgS z
    have hcomp : χ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap c V g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.translate (c.coaction V) x γ := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap, ← RingHom.comp_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.eval₂_comp_mapRingHom, hxt]; rfl
    have hQ' : Q = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap c V g)) z := by
      ext1
      change Q.asIdeal = Ideal.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap c V g) (RingHom.ker χ)
      rw [hQ, ← hcomp, RingHom.comap_ker]
    change V.2.fromSpec Q ∈ S
    rw [hQ']; exact hz
  let P0 := V.2.primeIdealOf ⟨y, hyV⟩
  have hP0 : V.2.fromSpec P0 = y := V.2.fromSpec_primeIdealOf ⟨y, hyV⟩
  have hP0S : P0 ∈ 𝒮 := by change V.2.fromSpec P0 ∈ S; rw [hP0]; exact hyS
  obtain ⟨f, l, hfl, hfP, hfQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.isOpen_orbit_stable (c.coaction V) (hc.2.2.1 V hV) (hc.2.2.2.1 V hV) 𝒮 hopen htr P0 hP0S
  refine ⟨f, l, hfl, ?_, fun w hw => ?_⟩
  · rw [← hP0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.fromSpec_mem_basicOpen_iff]; exact hfP
  · have hwV : w ∈ V.1 := X.basicOpen_le f hw
    have hPw := V.2.fromSpec_primeIdealOf ⟨w, hwV⟩
    have h1 : V.2.primeIdealOf ⟨w, hwV⟩ ∈ 𝒮 := by
      apply hfQ
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.fromSpec_mem_basicOpen_iff, hPw]; exact hw
    change V.2.fromSpec (V.2.primeIdealOf ⟨w, hwV⟩) ∈ S at h1
    rw [hPw] at h1; exact h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ActionMaps
