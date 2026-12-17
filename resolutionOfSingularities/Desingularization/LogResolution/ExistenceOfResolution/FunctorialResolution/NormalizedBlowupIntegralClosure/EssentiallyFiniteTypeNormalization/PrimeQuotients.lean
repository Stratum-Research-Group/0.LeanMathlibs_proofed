import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.NoetherianLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.PrimeQuotients
universe u

section

open scoped nonZeroDivisors

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.minimalPrimes_isPrime {A : Type*} [CommRing A] (P : minimalPrimes A) : (P : Ideal A).IsPrime := P.2.1.1

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.minimalPrimes_isPrime

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.finite_integralClosure_of_forall_prime_quotient (k A : Type u) [CommRing k] [IsNoetherianRing k] [CommRing A] [IsReduced A] [Algebra k A]
    (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.IsEssentiallyFiniteType k A)
    (hdom : ∀ P : Ideal A, P.IsPrime →
      Module.Finite (A ⧸ P) (integralClosure (A ⧸ P) (FractionRing (A ⧸ P)))) :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  classical
  haveI : IsNoetherianRing A := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.isNoetherianRing_of_essFiniteType k A hA
  haveI : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  let g : A →+* ((P : minimalPrimes A) → FractionRing (A ⧸ (P : Ideal A))) :=
    RingHom.pi fun P => algebraMap A (FractionRing (A ⧸ (P : Ideal A)))
  have hgP : ∀ (P : minimalPrimes A) (a : A), g a P =
      algebraMap (A ⧸ (P : Ideal A)) (FractionRing (A ⧸ (P : Ideal A))) (Ideal.Quotient.mk _ a) := by
    intro P a
    exact IsScalarTower.algebraMap_apply A (A ⧸ (P : Ideal A)) (FractionRing (A ⧸ (P : Ideal A))) a
  have hg0 : ∀ (P : minimalPrimes A) (a : A), g a P = 0 → a ∈ (P : Ideal A) := by
    intro P a h
    rw [hgP, ← map_zero (algebraMap (A ⧸ (P : Ideal A)) (FractionRing (A ⧸ (P : Ideal A))))] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 (IsFractionRing.injective _ _ h)
  have hg : ∀ s : A⁰, IsUnit (g s) := by
    intro s
    refine Pi.isUnit_iff.2 fun P => isUnit_iff_ne_zero.2 fun h => ?_
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes (hg0 P s h) P.2 s.2
  let Φ : FractionRing A →+* ((P : minimalPrimes A) → FractionRing (A ⧸ (P : Ideal A))) :=
    IsLocalization.lift hg
  have hΦ : ∀ a : A, Φ (algebraMap A (FractionRing A) a) = g a := fun a => IsLocalization.lift_eq hg a
  have hΦinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun z hz => ?_
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective A⁰ z
    have h1 : g a = 0 := by
      rw [← hΦ, ← IsLocalization.mk'_spec (FractionRing A) a s, map_mul, hz, zero_mul]
    have ha : a = 0 := by
      have hmem : a ∈ sInf (⊥ : Ideal A).minimalPrimes :=
        Ideal.mem_sInf.2 fun P hP => hg0 ⟨P, hP⟩ a (congrFun h1 ⟨P, hP⟩)
      rwa [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at hmem
    simp [ha]
  have hint : ∀ (P : minimalPrimes A) (x : FractionRing A), IsIntegral A x →
      IsIntegral (A ⧸ (P : Ideal A)) (Φ x P) := by
    intro P x hx
    refine IsIntegral.map_of_comp_eq (Ideal.Quotient.mk (P : Ideal A)) ((Pi.evalRingHom _ P).comp Φ) ?_ hx
    ext a
    simp [hΦ, hgP]
  have hfin : ∀ P : minimalPrimes A, Module.Finite A (integralClosure (A ⧸ (P : Ideal A))
      (FractionRing (A ⧸ (P : Ideal A)))) := by
    intro P
    haveI := hdom (P : Ideal A) inferInstance
    exact Module.Finite.trans (A ⧸ (P : Ideal A)) _
  let f : integralClosure A (FractionRing A) →ₗ[A]
      ((P : minimalPrimes A) → integralClosure (A ⧸ (P : Ideal A)) (FractionRing (A ⧸ (P : Ideal A)))) :=
    { toFun := fun x P => ⟨Φ x P, hint P x x.2⟩
      map_add' := fun x y => by ext P; simp
      map_smul' := fun a x => by
        ext P
        simp [Algebra.smul_def, hΦ, g] }
  have hfinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply hΦinj
    funext P
    exact congrArg Subtype.val (congrFun hxy P)
  exact Module.Finite.of_injective f hfinj

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.uliftInt_ringHom_ext {R : Type*} [Ring R] (f g : ULift.{u} ℤ →+* R) : f = g := by
  have h := RingHom.ext_int (f.comp ULift.ringEquiv.symm.toRingHom) (g.comp ULift.ringEquiv.symm.toRingHom)
  ext x
  rcases x with ⟨n⟩
  exact RingHom.congr_fun h n

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.residueMap (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* ULift.{u} (ZMod p) :=
  IsLocalization.lift (M := _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (g := (ULift.ringEquiv.symm.toRingHom).comp ((Int.castRingHom (ZMod p)).comp ULift.ringEquiv.toRingHom))
    (fun y => ((IsUnit.mem_submonoid_iff _).1 y.2).map ULift.ringEquiv.symm.toRingHom)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.ringHom_eq_castHom_comp_residueMap (p : ℕ) [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p] (f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* B) :
    f = ((ZMod.castHom (dvd_refl p) B).comp ULift.ringEquiv.toRingHom).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.residueMap p) :=
  IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.uliftInt_ringHom_ext _ _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.PrimeQuotients
