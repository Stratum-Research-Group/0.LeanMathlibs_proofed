import Desingularization.FunctorialResolution.RegularityAlongSmooth.BaseAndFiberCriterion
import Desingularization.FunctorialResolution.Ingredients.RegularityAlongSmoothMaps
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.FunctorialResolution.RegularityAlongSmooth

theorem isIso_stalkMap_of_flat_preimmersion {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g] [IsPreimmersion g] (x : X) :
    IsIso (g.stalkMap x) := by
  letI : Algebra (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := (g.stalkMap x).hom.toAlgebra
  haveI : Module.Flat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := Flat.stalkMap g x
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  haveI : Module.FaithfullyFlat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (g.stalkMap x) :=
    FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, g.stalkMap_surjective x⟩

instance flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  show Flat (Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec)
  have : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    rw [Flat.SpecMap_iff]
    let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hxU⟩
    exact IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  have := hU.isOpenImmersion_fromSpec
  infer_instance

theorem localization_stalk_iso : Ingredients.LocalizationStalkIso.{u} := by
  intro X Z f x z
  exact isIso_stalkMap_of_flat_preimmersion _ z

theorem stalk_equiv_localization {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(S, U)) (x : S)
    (hx : hU.fromSpec p = x) : Nonempty (S.presheaf.stalk x ≃+* Localization.AtPrime p.asIdeal) := by
  have hxU : x ∈ U := by
    have hr : x ∈ Set.range hU.fromSpec := ⟨p, hx⟩
    rwa [hU.range_fromSpec] at hr
  have hpx : hU.primeIdealOf ⟨x, hxU⟩ = p := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [hU.fromSpec_primeIdealOf, hx]
  letI : Algebra Γ(S, U) (S.presheaf.stalk x) := (S.presheaf.germ U x hxU).hom.toAlgebra
  haveI := hU.isLocalization_stalk ⟨x, hxU⟩
  rw [hpx] at this
  exact ⟨(IsLocalization.algEquiv p.asIdeal.primeCompl _ (Localization.AtPrime p.asIdeal)).toRingEquiv⟩

theorem regular_stalk_iff_of_smooth (hRF : Ingredients.RegularIffOfFlatWithRegularClosedFiber.{u}) {P B : Scheme.{u}} (g : P ⟶ B) [Smooth g] (z : P) :
    IsRegularLocalRing (B.presheaf.stalk (g z)) ↔ IsRegularLocalRing (P.presheaf.stalk z) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hgzV, -⟩ :=
    B.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g z)) isOpen_univ
  replace hV : IsAffineOpen V := hV
  have hzV : z ∈ g ⁻¹ᵁ V := hgzV
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, hUV⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open hzV (g ⁻¹ᵁ V).isOpen
  replace hU : IsAffineOpen U := hU
  have e : U ≤ g ⁻¹ᵁ V := hUV
  let φ := (g.appLE V U e).hom
  letI : Algebra Γ(B, V) Γ(P, U) := φ.toAlgebra
  haveI : Algebra.Smooth Γ(B, V) Γ(P, U) := g.smooth_appLE hV hU e
  set p := hV.primeIdealOf ⟨g z, hgzV⟩ with hp
  set q := hU.primeIdealOf ⟨z, hzU⟩ with hq
  have hcomap : q.asIdeal.comap (algebraMap Γ(B, V) Γ(P, U)) = p.asIdeal := by
    have key : hV.fromSpec (Spec.map (g.appLE V U e) q) = g (hU.fromSpec q) :=
      congrArg (fun f : Spec Γ(P, U) ⟶ B => f q) (IsAffineOpen.SpecMap_appLE_fromSpec g hV hU e)
    have h2 : Spec.map (g.appLE V U e) q = p :=
      hV.fromSpec.isOpenEmbedding.injective (key.trans ((congrArg g (hU.fromSpec_primeIdealOf ⟨z, hzU⟩)).trans
        (hV.fromSpec_primeIdealOf ⟨g z, hgzV⟩).symm))
    rw [← h2]
    rfl
  haveI : q.asIdeal.LiesOver p.asIdeal := ⟨hcomap.symm⟩
  letI := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  obtain ⟨eB⟩ := stalk_equiv_localization hV p (g z) (hV.fromSpec_primeIdealOf _)
  obtain ⟨eP⟩ := stalk_equiv_localization hU q z (hU.fromSpec_primeIdealOf _)
  constructor
  · intro h
    haveI := h
    haveI : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := IsRegularLocalRing.of_ringEquiv eB
    haveI : IsNoetherianRing (Localization.AtPrime q.asIdeal) :=
      noetherian_localization_of_smooth p.asIdeal q.asIdeal
    haveI := (smooth_regular_iff hRF p.asIdeal q.asIdeal).mp inferInstance
    exact IsRegularLocalRing.of_ringEquiv eP.symm
  · intro h
    haveI := h
    haveI : IsRegularLocalRing (Localization.AtPrime q.asIdeal) := IsRegularLocalRing.of_ringEquiv eP
    haveI : IsNoetherianRing (Localization.AtPrime p.asIdeal) :=
      noetherian_base_of_smooth p.asIdeal q.asIdeal
    haveI := (smooth_regular_iff hRF p.asIdeal q.asIdeal).mpr inferInstance
    exact IsRegularLocalRing.of_ringEquiv eB.symm

end Desingularization.FunctorialResolution.RegularityAlongSmooth
