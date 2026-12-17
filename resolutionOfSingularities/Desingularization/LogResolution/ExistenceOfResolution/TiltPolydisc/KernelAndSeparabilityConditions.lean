import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeEtaleCondition
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.KernelAndSeparabilityConditions
open Polynomial IsLocalRing
section
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime (p : ℕ) : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] (n : ℕ) (S S' B : Type u) [CommRing S] [CommRing S']
    [CommRing B] [IsDomain B] [Algebra Λ S] [Algebra Λ S'] [Algebra Λ B]
    (t t' : Fin n → S') (Φ : S →ₐ[Λ] S') (ts : Fin n → S) (E : S) (β : S' →ₐ[Λ] B) (xp : S'),
    (MvPolynomial.aeval (R := Λ) ts).toRingHom.FormallyEtale → (MvPolynomial.aeval (R := Λ) ts).toRingHom.FiniteType →
    (MvPolynomial.aeval (R := Λ) t').toRingHom.FormallyEtale → (MvPolynomial.aeval (R := Λ) t').toRingHom.FiniteType →
    (∀ i, t i = Φ (ts i)) → E = (p : S) →
    IsDomain (S ⧸ Ideal.span {E}) → β (Φ E) = 0 →
    (∃ M : Submonoid S', (∀ m ∈ M, IsUnit (β m)) ∧ (∀ b : B, ∃ y : S', ∃ m ∈ M, β m * b = β y) ∧
      ∀ y, β y = 0 ↔ ∃ m ∈ M, m * y ∈ Ideal.span {Φ E}) →
    β xp ≠ 0 →
    Submodule.span (Localization.Away (β xp)) (Set.range fun i =>
      KaehlerDifferential.D Λ (Localization.Away (β xp)) (algebraMap B _ (β (t i)))) = ⊤ →
    (∀ s : S, β (Φ s) = 0 ↔ s ∈ Ideal.span {E}) ∧
    ∀ b : B, ∃ f : Polynomial S, f.leadingCoeff ∉ Ideal.span {E} ∧
      (f.map (β.toRingHom.comp Φ.toRingHom)).eval b = 0 ∧
      (f.map ((algebraMap B (FractionRing B)).comp (β.toRingHom.comp Φ.toRingHom))).Separable

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityOfEqualTrdeg (p : ℕ) : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [CharZero Λ] (n d : ℕ) (S S' B : Type u) [CommRing S]
    [CommRing S'] [CommRing B] [IsDomain B] [Algebra Λ S] [Algebra Λ S'] [Algebra Λ B]
    (t t' : Fin n → S') (Φ : S →ₐ[Λ] S') (ts : Fin n → S) (E : S) (β : S' →ₐ[Λ] B) (xp : S'),
    (MvPolynomial.aeval (R := Λ) ts).toRingHom.FormallyEtale → (MvPolynomial.aeval (R := Λ) ts).toRingHom.FiniteType →
    (MvPolynomial.aeval (R := Λ) t').toRingHom.FormallyEtale → (MvPolynomial.aeval (R := Λ) t').toRingHom.FiniteType →
    (∀ i, t i = Φ (ts i)) →
    ∀ _ : IsDomain (S ⧸ Ideal.span {E}), β (Φ E) = 0 → β (p : S') ≠ 0 → Function.Injective (algebraMap Λ B) →
    (∃ M : Submonoid S', (∀ m ∈ M, IsUnit (β m)) ∧ (∀ b : B, ∃ y : S', ∃ m ∈ M, β m * b = β y) ∧
      ∀ y, β y = 0 ↔ ∃ m ∈ M, m * y ∈ Ideal.span {Φ E}) →
    β xp ≠ 0 →
    Submodule.span (Localization.Away (β xp)) (Set.range fun i =>
      KaehlerDifferential.D Λ (Localization.Away (β xp)) (algebraMap B _ (β (t i)))) = ⊤ →
    Algebra.trdeg Λ (S ⧸ Ideal.span {E}) = d → Algebra.trdeg Λ B = d →
    (∀ s : S, β (Φ s) = 0 ↔ s ∈ Ideal.span {E}) ∧
    ∀ b : B, ∃ f : Polynomial S, f.leadingCoeff ∉ Ideal.span {E} ∧
      (f.map (β.toRingHom.comp Φ.toRingHom)).eval b = 0 ∧
      (f.map ((algebraMap B (FractionRing B)).comp (β.toRingHom.comp Φ.toRingHom))).Separable

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.KernelAndSeparabilityConditions
