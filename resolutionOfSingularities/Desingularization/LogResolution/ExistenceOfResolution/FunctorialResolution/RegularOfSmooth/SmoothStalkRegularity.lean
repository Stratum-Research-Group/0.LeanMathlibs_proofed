import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfSmoothOverField
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfSmoothOverFieldSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothStalkRegularity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.PullbackToLocalSchemeStalkIso : Prop :=
  ∀ (X Z : Scheme.{u}) (f : Z ⟶ X) (x : X) (z : (pullback f (X.fromSpecStalk x) : Scheme.{u})),
    IsIso ((pullback.fst f (X.fromSpecStalk x)).stalkMap z)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isIso_stalkMap_of_flat_of_isPreimmersion {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g] [IsPreimmersion g] (x : X) :
    IsIso (g.stalkMap x) := by
  have hflat : (g.stalkMap x).hom.Flat := Flat.stalkMap g x
  have hsurj := g.stalkMap_surjective x
  let _ := (g.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := hflat
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj := FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  show Flat (Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec)
  have : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    rw [Flat.SpecMap_iff]
    let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hxU⟩
    exact IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  have := hU.isOpenImmersion_fromSpec
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isIso_stalkMap_pullback_fst_fromSpecStalk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.PullbackToLocalSchemeStalkIso.{u} := fun _ _ f x z =>
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isIso_stalkMap_of_flat_of_isPreimmersion (pullback.fst f (Scheme.fromSpecStalk _ x)) z

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.nonempty_stalk_ringEquiv_localization {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(S, U)) (x : S)
    (hx : hU.fromSpec p = x) : Nonempty (S.presheaf.stalk x ≃+* Localization.AtPrime p.asIdeal) := by
  subst hx
  have hp : hU.fromSpec p ∈ U := by
    have h1 : hU.fromSpec p ∈ Set.range hU.fromSpec := Set.mem_range_self (f := hU.fromSpec) p
    rw [hU.range_fromSpec] at h1
    exact h1
  let _ : Algebra Γ(S, U) (S.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨hU.fromSpec p, hp⟩
  have _ : IsLocalization.AtPrime (S.presheaf.stalk (hU.fromSpec p)) p.asIdeal :=
    hU.isLocalization_stalk' p hp
  exact ⟨(IsLocalization.algEquiv p.asIdeal.primeCompl (S.presheaf.stalk (hU.fromSpec p))
    (Localization.AtPrime p.asIdeal)).toRingEquiv⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_stalk_iff_of_smooth (hRF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularIffOfFlatRegularClosedFiber.{u}) {P B : Scheme.{u}} (g : P ⟶ B) [Smooth g] (z : P) :
    IsRegularLocalRing (B.presheaf.stalk (g z)) ↔ IsRegularLocalRing (P.presheaf.stalk z) := by
  obtain ⟨_, ⟨V, hV : IsAffineOpen V, rfl⟩, hzV, -⟩ :=
    B.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g z)) isOpen_univ
  obtain ⟨_, ⟨U, hU : IsAffineOpen U, rfl⟩, hzU, hUV⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open (show z ∈ g ⁻¹ᵁ V from hzV) (g ⁻¹ᵁ V).2
  have e : U ≤ g ⁻¹ᵁ V := hUV
  have hsm : (g.appLE V U e).hom.Smooth :=
    HasRingHomProperty.appLE (P := @Smooth) g inferInstance ⟨V, hV⟩ ⟨U, hU⟩ e
  let _ : Algebra Γ(B, V) Γ(P, U) := (g.appLE V U e).hom.toAlgebra
  have : Algebra.Smooth Γ(B, V) Γ(P, U) := hsm
  let Q := hU.primeIdealOf ⟨z, hzU⟩
  let p : Ideal Γ(B, V) := Q.asIdeal.comap (algebraMap Γ(B, V) Γ(P, U))
  have : Q.asIdeal.LiesOver p := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver p Q.asIdeal
  have hQ : hU.fromSpec Q = z := hU.fromSpec_primeIdealOf ⟨z, hzU⟩
  have hp : hV.fromSpec ⟨p, inferInstance⟩ = g z := by
    have h2 := congrArg (fun φ : Spec Γ(P, U) ⟶ B => φ (show Spec Γ(P, U) from Q))
      (IsAffineOpen.SpecMap_appLE_fromSpec g hV hU e)
    rw [← hQ]
    exact h2
  obtain ⟨eP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.nonempty_stalk_ringEquiv_localization hU Q z hQ
  obtain ⟨eB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.nonempty_stalk_ringEquiv_localization hV ⟨p, inferInstance⟩ (g z) hp
  constructor
  · intro h
    have h1 : IsRegularLocalRing (Localization.AtPrime p) := IsRegularLocalRing.of_ringEquiv eB
    have : IsNoetherianRing (Localization.AtPrime Q.asIdeal) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isNoetherianRing_atPrime_of_smooth_of_base p Q.asIdeal
    have h2 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_iff_of_smooth hRF p Q.asIdeal).mp h1
    exact IsRegularLocalRing.of_ringEquiv eP.symm
  · intro h
    have h1 : IsRegularLocalRing (Localization.AtPrime Q.asIdeal) := IsRegularLocalRing.of_ringEquiv eP
    have : IsNoetherianRing (Localization.AtPrime p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isNoetherianRing_atPrime_base_of_smooth p Q.asIdeal
    have h2 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.isRegularLocalRing_iff_of_smooth hRF p Q.asIdeal).mpr h1
    exact IsRegularLocalRing.of_ringEquiv eB.symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothStalkRegularity
