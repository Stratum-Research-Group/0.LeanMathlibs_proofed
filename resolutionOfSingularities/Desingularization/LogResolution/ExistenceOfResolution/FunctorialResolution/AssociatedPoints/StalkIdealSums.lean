import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.StalkIdealConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.AvoidingAssociatedPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdealSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.StalkIdealSums
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.mem_stalkIdeal_sup_of_mul_mem {X : Scheme.{u}} [IsLocallyNoetherian X] (J1 J2 : X.IdealSheafData) (U : X.affineOpens)
    (g : Γ(X, ⊤))
    (hg : ∀ p : PrimeSpectrum Γ(X, U.1),
      p.asIdeal ∈ associatedPrimes Γ(X, U.1) (Γ(X, U.1) ⧸ (J1.ideal U ⊔ J2.ideal U)) →
        U.2.fromSpec p ∈ X.basicOpen g)
    (x : X) (hx : x ∈ (U : X.Opens)) (r : X.presheaf.stalk x)
    (h : (X.presheaf.germ ⊤ x trivial).hom g * r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J1 x ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J2 x) :
    r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J1 x ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J2 x := by
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  set gU : Γ(X, U.1) := (X.presheaf.map (homOfLE le_top : U.1 ⟶ ⊤).op).hom g with hgU
  have hgerm : (X.presheaf.germ ⊤ x trivial).hom g = (X.presheaf.germ U.1 x hx).hom gU := by
    rw [hgU]
    exact (TopCat.Presheaf.germ_res_apply X.presheaf _ x hx g).symm
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ J1 U x hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ J2 U x hx, ← Ideal.map_sup] at h ⊢
  rw [hgerm] at h
  have hreg : ∀ a, gU * a ∈ J1.ideal U ⊔ J2.ideal U → a ∈ J1.ideal U ⊔ J2.ideal U := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.mem_of_mul_mem_of_not_mem_associatedPrimes
    intro p hp hgp
    let P : PrimeSpectrum Γ(X, U.1) := ⟨p, hp.isPrime⟩
    have h1 := hg P hp
    have hU : U.2.fromSpec P ∈ (U : X.Opens) := by
      exact U.2.range_fromSpec.subset ⟨P, rfl⟩
    have h2 : U.2.fromSpec P ∈ X.basicOpen gU := by
      rw [hgU, Scheme.basicOpen_res]; exact ⟨hU, h1⟩
    have h3 : P ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen gU := h2
    rw [U.2.fromSpec_preimage_basicOpen] at h3
    exact (PrimeSpectrum.mem_basicOpen _ _).1 h3 hgp
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (U := U.1) ⟨x, hx⟩
  have hloc := U.2.isLocalization_stalk ⟨x, hx⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.mem_map_of_mul_mem_localization (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ gU hreg r h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AssociatedPoints.StalkIdealSums
