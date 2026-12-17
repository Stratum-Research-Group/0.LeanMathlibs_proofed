import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.NoetherianLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.PrimeQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FinitenessOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationFiniteSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.IntLocalization
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.finite_integralClosure_of_isDomain_over_intLocalization (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B] [IsDomain B] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B]
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.IsEssentiallyFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B) : Module.Finite B (integralClosure B (FractionRing B)) := by
  classical
  rcases CharP.char_is_prime_or_zero B (ringChar B) with hq | hq
  · have hqp : ringChar B = p := by
      by_contra hne
      have hmem : (ULift.up.{u} ((ringChar B : ℕ) : ℤ)) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p := by
        change IsUnit (((ringChar B : ℕ) : ℤ) : ZMod p)
        have h0 : (((ringChar B : ℕ) : ℤ) : ZMod p) ≠ 0 := by
          rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq).1 hd).symm
        exact Ne.isUnit h0
      have hu : IsUnit (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B
          (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (ULift.up ((ringChar B : ℕ) : ℤ)))) :=
        (IsLocalization.map_units (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (⟨_, hmem⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p)).map _
      have hval : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
          (ULift.up ((ringChar B : ℕ) : ℤ))) = ((ringChar B : ℕ) : B) := by
        rw [← RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.uliftInt_ringHom_ext ((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B).comp (algebraMap _ _))
          ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom)]
        simp
      rw [hval, ringChar.Nat.cast_ringChar] at hu
      exact not_isUnit_zero hu
    haveI : CharP B p := hqp ▸ ringChar.charP B
    letI : Algebra (ULift.{u} (ZMod p)) B :=
      ((ZMod.castHom (dvd_refl p) B).comp ULift.ringEquiv.toRingHom).toAlgebra
    obtain ⟨C, ⟨S, hS⟩, hC⟩ := h
    have hfac := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.ringHom_eq_castHom_comp_residueMap p (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B)
    let C' : Subalgebra (ULift.{u} (ZMod p)) B := Algebra.adjoin _ (S : Set B)
    have hCC' : ∀ c ∈ C, c ∈ C' := by
      intro c hc
      rw [← hS] at hc
      induction hc using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin hx
      | algebraMap r =>
        rw [hfac]
        exact C'.algebraMap_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.residueMap p r)
      | add x y _ _ hx hy => exact C'.add_mem hx hy
      | mul x y _ _ hx hy => exact C'.mul_mem hx hy
    have h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.IsEssentiallyFiniteType (ULift.{u} (ZMod p)) B := ⟨C', ⟨S, rfl⟩, fun a => by
      obtain ⟨c, hc, u', hu, hu', hau⟩ := hC a
      exact ⟨c, hCC' c hc, u', hCC' u' hu, hu', hau⟩⟩
    haveI : FaithfulSMul (ULift.{u} (ZMod p)) (FractionRing B) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.finite_integralClosure_of_isDomain (ULift.{u} (ZMod p)) B (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizationFinite_uLift_zmod p) h'
  · haveI : CharP B 0 := hq ▸ ringChar.charP B
    haveI : CharZero B := CharP.charP_to_charZero B
    have hinj : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) x
      have h1 := IsLocalization.mk'_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) a s
      have h2 : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) a) = ((a.down : ℤ) : B) := by
        rw [← RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.uliftInt_ringHom_ext ((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B).comp (algebraMap _ _))
          ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom)]
        rfl
      rw [← h1, map_mul, hx, zero_mul] at h2
      have ha : a.down = 0 := by exact_mod_cast h2.symm
      have ha' : a = 0 := ULift.ext ha
      simp [ha', IsLocalization.mk'_zero]
    haveI : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (FractionRing B) := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
      rw [IsScalarTower.algebraMap_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B (FractionRing B)]
      exact (IsFractionRing.injective B (FractionRing B)).comp hinj)
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.finite_integralClosure_of_isDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizationFinite_of_isDiscreteValuationRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.finite_integralClosure_over_intLocalization (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsReduced A] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A]
    (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.IsEssentiallyFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A) : Module.Finite A (integralClosure A (FractionRing A)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.finite_integralClosure_of_forall_prime_quotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A hA fun P hP => by
    haveI := hP
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.finite_integralClosure_of_isDomain_over_intLocalization p (A ⧸ P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.isEssentiallyFiniteType_quotient hA P)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.isEssentiallyFiniteType_of_comm_square {Z k B O A : Type*} [CommRing Z] [CommRing k] [CommRing B] [CommRing O] [CommRing A]
    (ζ : Z →+* k) (ι : k →+* O) (α : Z →+* B) (β : B →+* O) (φ : O →+* A) (hcomm : ι.comp ζ = β.comp α)
    (hα : α.FiniteType) (hφ : φ.FiniteType)
    (hβ : ∀ o : O, ∃ b s : B, IsUnit (β s) ∧ o * β s = β b) :
    @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.IsEssentiallyFiniteType k A _ _ (φ.comp ι).toAlgebra := by
  classical
  letI : Algebra k A := (φ.comp ι).toAlgebra
  letI : Algebra Z B := α.toAlgebra
  letI : Algebra O A := φ.toAlgebra
  obtain ⟨T, hT⟩ := hα.out
  obtain ⟨X, hX⟩ := hφ.out
  let C : Subalgebra k A := Algebra.adjoin k ((X : Set A) ∪ (φ.comp β) '' (T : Set B))
  have hB : ∀ b : B, φ (β b) ∈ C := by
    intro b
    have hb : b ∈ Algebra.adjoin Z (T : Set B) := hT ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
    | algebraMap r =>
      have e : φ (β (algebraMap Z B r)) = algebraMap k A (ζ r) := by
        change φ ((β.comp α) r) = φ (ι (ζ r))
        rw [← hcomm]
        rfl
      rw [e]
      exact C.algebraMap_mem _
    | add x y _ _ hx hy => simpa only [map_add] using C.add_mem hx hy
    | mul x y _ _ hx hy => simpa only [map_mul] using C.mul_mem hx hy
  refine ⟨C, ⟨X ∪ T.image (φ.comp β), by rw [Finset.coe_union, Finset.coe_image]⟩, fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin O (X : Set A) := hX ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact ⟨x, Algebra.subset_adjoin (Or.inl hx), 1, C.one_mem, isUnit_one, mul_one x⟩
  | algebraMap o =>
    obtain ⟨b, s, hs, h⟩ := hβ o
    refine ⟨φ (β b), hB b, φ (β s), hB s, hs.map φ, ?_⟩
    change φ o * φ (β s) = φ (β b)
    rw [← map_mul, h]
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, u, hu, hu', h⟩ := hx
    obtain ⟨c', hc', u', hu2, hu'', h'⟩ := hy
    exact ⟨c * u' + c' * u, C.add_mem (C.mul_mem hc hu2) (C.mul_mem hc' hu), u * u', C.mul_mem hu hu2,
      hu'.mul hu'', by rw [← h, ← h']; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, u, hu, hu', h⟩ := hx
    obtain ⟨c', hc', u', hu2, hu'', h'⟩ := hy
    exact ⟨c * c', C.mul_mem hc hc', u * u', C.mul_mem hu hu2, hu'.mul hu'', by rw [← h, ← h']; ring⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.IntLocalization
