import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RelativelyPerfectFormallyEtale
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ToricChart
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Finite
universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FiniteFrobenius
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

theorem exists_finite_frobenius_and_flat_formallyEtale_map (p : ℕ) [Fact p.Prime] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (B : Type u) [CommRing B]
    [CharP B p] [IsNoetherianRing B] [Algebra (ToricPolynomialRing (ZMod p) Q c) B] [CharP (ToricPolynomialRing (ZMod p) Q c) p]
    (hF : (frobenius B p).Finite) (hfl : Module.Flat (ToricPolynomialRing (ZMod p) Q c) B) (hrp : IsRelativelyPerfect p (ToricPolynomialRing (ZMod p) Q c) B)
    {S : Type w} [CommRing S] (χ : Multiplicative Q →* S) (y : Fin c → S) (ψ : S ⧸ Ideal.span {(p : S)} ≃+* B)
    (h1 : ∀ q : Q, ψ (Ideal.Quotient.mk _ (χ (Multiplicative.ofAdd q))) =
      algebraMap (ToricPolynomialRing (ZMod p) Q c) B (toricMonomial (ZMod p) Q c q))
    (h2 : ∀ i, ψ (Ideal.Quotient.mk _ (y i)) = algebraMap (ToricPolynomialRing (ZMod p) Q c) B (MvPolynomial.X i)) :
    (∃ F : S ⧸ Ideal.span {((p : ℕ) : S)} →+* S ⧸ Ideal.span {((p : ℕ) : S)}, (∀ x, F x = x ^ p) ∧ F.Finite) ∧
    ∃ φ : ToricPolynomialRing (ZMod p) Q c →+* S ⧸ Ideal.span {((p : ℕ) : S)},
      IsToricPolynomialCompatible Q c p χ y φ ∧ φ.Flat ∧ φ.FormallyEtale := by
  refine ⟨⟨ψ.symm.toRingHom.comp ((frobenius B p).comp ψ.toRingHom), fun x => ?_, ?_⟩,
    ψ.symm.toRingHom.comp (algebraMap _ B), ⟨fun q => ?_, fun i => ?_⟩, ?_, ?_⟩
  · change ψ.symm (ψ x ^ p) = _
    rw [← map_pow, ψ.symm_apply_apply]
  · exact (RingHom.Finite.of_surjective _ ψ.symm.surjective).comp
      (hF.comp (RingHom.Finite.of_surjective _ ψ.surjective))
  · change ψ.symm (algebraMap _ B _) = _
    rw [← h1, ψ.symm_apply_apply]
  · change ψ.symm (algebraMap _ B _) = _
    rw [← h2, ψ.symm_apply_apply]
  · exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.2 hfl) (RingHom.Flat.of_bijective ψ.symm.bijective)
  · have hE : Algebra.FormallyEtale (ToricPolynomialRing (ZMod p) Q c) B := formallyEtaleOfRelativelyPerfect p _ B (Or.inl hfl) hrp
    letI := (ψ.symm.toRingHom.comp (algebraMap (ToricPolynomialRing (ZMod p) Q c) B)).toAlgebra
    exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := ψ.symm) fun _ => rfl)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FiniteFrobenius
