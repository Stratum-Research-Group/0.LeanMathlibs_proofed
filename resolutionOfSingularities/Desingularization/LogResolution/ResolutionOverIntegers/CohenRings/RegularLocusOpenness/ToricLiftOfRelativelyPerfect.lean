import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.ToricEtaleChartsModPow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.NoetherianOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.PAdicToricLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u

def ExistsPAdicLiftOfRelativelyPerfect (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q →
  ∀ (B : Type u) [CommRing B] [CharP B p] [IsNoetherianRing B] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (ZMod p) Q c) B]
    [CharP (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (ZMod p) Q c) p],
    (frobenius B p).Finite →
    Module.Flat (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (ZMod p) Q c) B → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsRelativelyPerfect p (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (ZMod p) Q c) B →
    ∃ (S : Type u) (_ : CommRing S) (χ : Multiplicative Q →* S) (y : Fin c → S)
      (ψ : S ⧸ Ideal.span {(p : S)} ≃+* B),
      (∀ s : S, (p : S) * s = 0 → s = 0) ∧ IsAdicComplete (Ideal.span {(p : S)}) S ∧
      (∃ F : S ⧸ Ideal.span {((p : ℕ) : S)} →+* S ⧸ Ideal.span {((p : ℕ) : S)}, (∀ x, F x = x ^ p) ∧ F.Finite) ∧
      (∃ φ1 : ToricPolynomialRing (ZMod p) Q c →+* S ⧸ Ideal.span {((p : ℕ) : S)},
        IsToricPolynomialCompatible Q c p χ y φ1 ∧ φ1.Flat ∧ φ1.FormallyEtale) ∧
      (∀ q : Q, ψ (Ideal.Quotient.mk _ (χ (Multiplicative.ofAdd q))) =
        algebraMap (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (ZMod p) Q c) B (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial (ZMod p) Q c q)) ∧
      ∀ i, ψ (Ideal.Quotient.mk _ (y i)) = algebraMap (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (ZMod p) Q c) B (MvPolynomial.X i)

theorem existsToricLiftOfFlatRelativelyPerfect_of_existsPAdicLift (p : ℕ) [Fact p.Prime] (hPAdicLift : ExistsPAdicLiftOfRelativelyPerfect.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricLiftOfFlatRelativelyPerfect.{u} p := by
  intro r Q c hQ B _ _ _ _ _ hfin hflat hrp
  obtain ⟨S, _, χ, y, ψ, hptf, hcompl, hffin, ⟨φ1, hc1, hfl1, hfe1⟩, hχ, hy⟩ :=
    hPAdicLift Q c hQ B hfin hflat hrp
  have := hcompl
  have hNq : IsNoetherianRing (S ⧸ Ideal.span {(p : S)}) := isNoetherianRing_of_ringEquiv B ψ.symm
  have hN : IsNoetherianRing S := AdicNoetherian.isNoetherianRing_of_isAdicComplete (p : S) hNq
  exact ⟨S, inferInstance,
    { toric := hQ, χ := χ, y := y, noeth := hN, ptf := hptf, complete := hcompl, ffin := hffin,
      flat1 := ⟨φ1, hc1, hfl1⟩, fe := ToricFormallyEtale.exists_formallyEtale_toricPolynomialRing_zmod_pow p Q c χ y hptf φ1 hc1 hfe1 }, ψ, hχ, hy⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.PAdicToricLift
