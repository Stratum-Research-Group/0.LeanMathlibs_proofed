import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationBlowupOfPowers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.IntegralClosureUnderRingMaps
open Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.map_mem_integralClosure_map {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A) {x : A}
    (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure I) : f x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure (I.map f) := by
  have hmem : ∀ r ∈ reesAlgebra I, Polynomial.map f r ∈ reesAlgebra (I.map f) := by
    intro r hr
    rw [mem_reesAlgebra_iff] at hr ⊢
    intro i
    rw [Polynomial.coeff_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f (hr i)
  let φ : reesAlgebra I →+* reesAlgebra (I.map f) :=
    ((Polynomial.mapRingHom f).comp (reesAlgebra I).val.toRingHom).codRestrict (reesAlgebra (I.map f))
      (fun r => hmem r.1 r.2)
  have h := IsIntegral.map_of_comp_eq φ (Polynomial.mapRingHom f) (by ext r : 1; rfl) hx
  show IsIntegral _ _
  simpa [Polynomial.map_monomial] using h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.image_integralClosure_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (I : Ideal A) :
    ((e : A →+* B) : A → B) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure I = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure (I.map (e : A →+* B)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.map_mem_integralClosure_map (e : A →+* B) I hx
  · intro hy
    refine ⟨e.symm y, ?_, by simp⟩
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.map_mem_integralClosure_map (e.symm : B →+* A) _ hy
    rwa [Ideal.map_map, RingEquiv.symm_comp, Ideal.map_id] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.image_integralClosure_pow_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (I : Ideal A) (n : ℕ) :
    ((e : A →+* B) : A → B) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure (I ^ n) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure (I.map (e : A →+* B) ^ n) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.image_integralClosure_ringEquiv, Ideal.map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.map_comp_pow_mul_span_integralClosure {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (g : A →+* B) (e : B ≃+* C)
    (I₀ K : Ideal A) (s d : ℕ) (JV : Ideal B) (hJ : JV = Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure (K.map g ^ d))) :
    I₀.map ((e : B →+* C).comp g) ^ s * Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure (K.map ((e : B →+* C).comp g) ^ d)) =
      (I₀.map g ^ s * JV).map (e : B →+* C) := by
  rw [hJ, Ideal.map_mul, Ideal.map_pow, Ideal.map_span, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.image_integralClosure_pow_ringEquiv, Ideal.map_map, Ideal.map_map]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.mem_integralClosure_of_mem {A : Type u} [CommRing A] (I : Ideal A) {x : A} (hx : x ∈ I) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure I := by
  have : (monomial 1 x : A[X]) ∈ reesAlgebra I := by
    rw [mem_reesAlgebra_iff]
    intro i
    rw [Polynomial.coeff_monomial_apply]
    split_ifs with h
    · subst h; simpa using hx
    · exact zero_mem _
  show IsIntegral _ _
  exact isIntegral_algebraMap (x := (⟨_, this⟩ : reesAlgebra I))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureUnderRingMaps.IntegralClosureUnderRingMaps
