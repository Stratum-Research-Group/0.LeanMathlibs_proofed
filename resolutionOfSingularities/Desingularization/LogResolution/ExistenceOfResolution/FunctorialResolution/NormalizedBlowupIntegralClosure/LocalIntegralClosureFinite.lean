import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.IntLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.PrimeQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.IntVarietyLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocalIntegralClosureFinite
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.surjective_ΓSpecIso_inv (R : CommRingCat.{u}) : Function.Surjective (Scheme.ΓSpecIso R).inv.hom :=
  (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).2

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.exists_prime_isUnit_of_localRing (O : Type u) [CommRing O] [IsLocalRing O] (g : ULift.{u} ℤ →+* O) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ∀ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p, IsUnit (g s) := by
  let κ := IsLocalRing.ResidueField O
  have hres : ∀ s : ULift.{u} ℤ, IsLocalRing.residue O (g s) = ((s.down : ℤ) : κ) := fun s => by
    rw [← RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.uliftInt_ringHom_ext ((IsLocalRing.residue O).comp g)
      ((Int.castRingHom κ).comp ULift.ringEquiv.toRingHom)]
    rfl
  have hunit : ∀ s, ((s.down : ℤ) : κ) ≠ 0 → IsUnit (g s) := fun s hs => by
    rw [← hres] at hs
    by_contra h
    exact hs ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)))
  rcases CharP.char_is_prime_or_zero κ (ringChar κ) with hq | hq
  · haveI : Fact (ringChar κ).Prime := ⟨hq⟩
    refine ⟨ringChar κ, inferInstance, fun s hs => hunit s ?_⟩
    haveI : CharP κ (ringChar κ) := ringChar.charP κ
    have hs' : IsUnit ((s.down : ℤ) : ZMod (ringChar κ)) := hs
    intro h0
    rw [CharP.intCast_eq_zero_iff κ (ringChar κ)] at h0
    rw [(CharP.intCast_eq_zero_iff (ZMod (ringChar κ)) (ringChar κ) _).2 h0] at hs'
    exact not_isUnit_zero hs'
  · refine ⟨2, ⟨Nat.prime_two⟩, fun s hs => hunit s ?_⟩
    haveI : CharP κ 0 := hq ▸ ringChar.charP κ
    haveI : CharZero κ := CharP.charP_to_charZero κ
    have hs' : IsUnit ((s.down : ℤ) : ZMod 2) := hs
    intro h0
    have h1 : s.down = 0 := by exact_mod_cast h0
    rw [h1, Int.cast_zero] at hs'
    exact not_isUnit_zero hs'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.localIntegralClosureFinite : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.LocalIntegralClosureFinite.{u} := by
  intro j R W w U
  haveI : IsReduced (R.localScheme W w) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.localNoetherianReduced j R W w).2
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isProper_tower_proj R W
  haveI : IsProper (R.localSchemeToSpecStalk W w) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.localSchemeToSpecStalk
    exact MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback _ _) inferInstance
  haveI := W.lft
  let O := W.X.presheaf.stalk w
  let φ : O →+* Γ(R.localScheme W w, U.1) :=
    ((R.localSchemeToSpecStalk W w).appLE ⊤ U.1 (by simp)).hom.comp (Scheme.ΓSpecIso O).inv.hom
  have hφ : φ.FiniteType :=
    RingHom.FiniteType.comp
      (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (R.localSchemeToSpecStalk W w) inferInstance
        ⟨⊤, isAffineOpen_top _⟩ U (by simp))
      (RingHom.FiniteType.of_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.surjective_ΓSpecIso_inv O))
  obtain ⟨U₀, hU₀, hw, -⟩ := exists_isAffineOpen_mem_and_subset (x := w) (U := ⊤) (by simp)
  let α : ULift.{u} ℤ →+* Γ(W.X, U₀) :=
    (W.s.appLE ⊤ U₀ (by simp)).hom.comp (Scheme.ΓSpecIso _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}).inv.hom
  have hα : α.FiniteType :=
    RingHom.FiniteType.comp
      (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) W.s inferInstance
        ⟨⊤, isAffineOpen_top _⟩ ⟨U₀, hU₀⟩ (by simp))
      (RingHom.FiniteType.of_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.surjective_ΓSpecIso_inv _))
  letI := W.X.presheaf.algebra_section_stalk (⟨w, hw⟩ : U₀)
  haveI hloc : IsLocalization.AtPrime (W.X.presheaf.stalk w) (hU₀.primeIdealOf ⟨w, hw⟩).asIdeal :=
    hU₀.isLocalization_stalk ⟨w, hw⟩
  let β : Γ(W.X, U₀) →+* O := algebraMap Γ(W.X, U₀) (W.X.presheaf.stalk w)
  have hβ : ∀ o : O, ∃ b s : Γ(W.X, U₀), IsUnit (β s) ∧ o * β s = β b := by
    intro o
    obtain ⟨⟨b, s⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (hU₀.primeIdealOf ⟨w, hw⟩).asIdeal.primeCompl o
    exact ⟨b, s, IsLocalization.map_units _ s, IsLocalization.mk'_spec _ b s⟩
  obtain ⟨p, hp, hunits⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.exists_prime_isUnit_of_localRing O (β.comp α)
  let ι : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* O :=
    IsLocalization.lift (M := _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (g := β.comp α) (fun s => hunits s s.2)
  have hcomm : ι.comp (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) = β.comp α := IsLocalization.lift_comp _
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Γ(R.localScheme W w, U.1) := (φ.comp ι).toAlgebra
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.finite_integralClosure_over_intLocalization p _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.isEssentiallyFiniteType_of_comm_square (algebraMap _ _) ι α β φ hcomm hα hφ hβ)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocalIntegralClosureFinite
