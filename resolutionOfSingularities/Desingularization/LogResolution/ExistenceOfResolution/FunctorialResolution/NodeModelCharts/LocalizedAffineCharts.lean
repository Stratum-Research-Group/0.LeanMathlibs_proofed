import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.YCoordinate
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.LocalizationAtPrimePoints
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.LocalizedAffineCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section
section

variable (p : ℕ) [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.ringHom_ulift_int_ext {T : Type u} [CommRing T] (f g : ULift.{u} ℤ →+* T) : f = g := by
  have h : f.comp ULift.ringEquiv.symm.toRingHom = g.comp ULift.ringEquiv.symm.toRingHom :=
    RingHom.ext_int _ _
  ext x
  exact congrArg (fun φ : ℤ →+* T => φ x.down) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.hom_spec_int_ext {X : Scheme.{u}} (a b : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) : a = b :=
  specULiftZIsTerminal.hom_ext a b

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.intCastHom (A : Type u) [CommRing A] : ULift.{u} ℤ →+* A :=
  (Int.castRingHom A).comp ULift.ringEquiv.toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.intCastHom_apply (A : Type u) [CommRing A] (n : ULift.{u} ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.intCastHom A n = ((n.down : ℤ) : A) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.map_primeToP_eq (A : Type u) [CommRing A] :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.intCastHom A) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p A := by
  ext x
  simp only [Submonoid.mem_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement, Algebra.algebraMapSubmonoid, Ideal.primeCompl]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨n.down, ?_, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.intCastHom_apply A n).symm⟩
    intro hmem
    have hmem' : n.down ∈ Ideal.span {(p : ℤ)} := hmem
    rw [Ideal.mem_span_singleton] at hmem'
    have hu : IsUnit ((n.down : ℤ) : ZMod p) := hn
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hmem'] at hu
    exact not_isUnit_zero hu
  · rintro ⟨m, hm, rfl⟩
    refine ⟨(m : ULift.{u} ℤ), ?_, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.intCastHom_apply]; simp⟩
    show IsUnit ((((m : ULift.{u} ℤ)).down : ℤ) : ZMod p)
    have hm' : ¬ (p : ℤ) ∣ m := fun h =>
      hm (show m ∈ Ideal.span {(p : ℤ)} from Ideal.mem_span_singleton.2 h)
    have : ((m : ZMod p)) ≠ 0 := fun h => hm' ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 h)
    simpa using (Ne.isUnit this)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isLocalization_map_primeToP (A : Type u) [CommRing A] :
    IsLocalization ((_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.intCastHom A)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.map_primeToP_eq]; infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isPushout_localizationPrimeToP (A : Type u) [CommRing A] :
    IsPushout (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.intCastHom A)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.intToLocalizationAtPrime.{u} p)
      (CommRingCat.ofHom (algebraMap A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A))) (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A))) :=
  CommRingCat.isPushout_of_isLocalization (Rₘ := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Sₘ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.intCastHom A) (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.ringHom_ulift_int_ext _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p)

variable {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) (U : X.affineOpens)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, U.1))) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrime s p :=
  pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, U.1)))) ≫ U.2.fromSpec)
    (Spec.map (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, U.1))))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.hom_spec_int_ext _ _)

@[reassoc]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart_comp_baseChange : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart p s U ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p =
    Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, U.1)))) ≫ U.2.fromSpec :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart_comp_structureMorphism : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart p s U ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrimeToSpec s p =
    Spec.map (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, U.1)))) :=
  pullback.lift_snd _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isPullback_localizedAffineChart : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U.1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, U.1)))))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart p s U) U.2.fromSpec (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) := by
  have hR := isPullback_SpecMap_of_isPushout _ _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isPushout_localizationPrimeToP p Γ(X, U.1))
  refine IsPullback.of_bot ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart_comp_baseChange p s U).symm (IsPullback.of_hasPullback s (Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.intToLocalizationAtPrime.{u} p)))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart_comp_structureMorphism, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.hom_spec_int_ext (U.2.fromSpec ≫ s) (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.intCastHom Γ(X, U.1))))]
  exact hR

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isOpenImmersion_localizedAffineChart : IsOpenImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart p s U) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isPullback_localizedAffineChart p s U)
    U.2.isOpenImmersion_fromSpec

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.LocalizedAffineCharts
