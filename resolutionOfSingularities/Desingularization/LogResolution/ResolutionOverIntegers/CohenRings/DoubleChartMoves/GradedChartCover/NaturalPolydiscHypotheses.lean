import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedChartCovers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

def ExistsGradedAdicCompletionAdjoin (p : ℕ) [Fact p.Prime] : Prop := ∀ {n : ℕ} (S : Type u) [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (nB l : ℕ)
  (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C l),
  ∃ (S₁ : Type u) (_ : CommRing S₁) (ι₁ : S →+* S₁) (bv : Fin nB → S₁),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisPair p (Fin.append (fun i => ι₁ (C.coord i)) bv) ∧ IsNoetherianRing S₁ ∧
    IsAdicComplete (Ideal.span {(p : S₁), ι₁ C.monomial}) S₁ ∧
    (∀ (M : ℕ) (z : S₁), ∃ y : MvPolynomial (Fin nB) S,
      z - MvPolynomial.eval₂Hom ι₁ bv y ∈ Ideal.span {(p : S₁), ι₁ C.monomial} ^ M) ∧
    (∀ (M : ℕ) (y : MvPolynomial (Fin nB) S),
      MvPolynomial.eval₂Hom ι₁ bv y ∈ Ideal.span {(p : S₁), ι₁ C.monomial} ^ M →
      y ∈ Ideal.span {(p : MvPolynomial (Fin nB) S), MvPolynomial.C C.monomial} ^ M) ∧
    ∃ 𝒢₁ : GradedModPowers S₁ (Ideal.span {(p : S₁), ι₁ C.monomial}) l,
      (∀ l' s, s ∈ 𝒢.𝒜 l' → ι₁ s ∈ 𝒢₁.𝒜 l') ∧ ∀ i, bv i ∈ 𝒢₁.𝒜 0

def WeightZeroOfMulEqWeightZero : Prop := ∀ {J : ℕ} (S : Type u) [CommRing S] [IsNoetherianRing S] (I : Ideal S) (𝒢 : GradedModPowers S I J)
  (a b v : S), a ∈ 𝒢.𝒜 0 → b ∈ 𝒢.𝒜 0 → IsSMulRegular S b → a = v * b → v ∈ 𝒢.𝒜 0

def WeightZeroOfCongrModHomogeneous (p : ℕ) : Prop := ∀ (SB : Type u) [CommRing SB] {d : ℕ} (tB : Fin d → SB), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisPair p tB →
  ∀ {J : ℕ} (S₁ : Type u) [CommRing S₁] [IsNoetherianRing S₁] (I₀ : Ideal S₁), (∃ N : ℕ, (p : S₁) ^ N ∈ I₀) →
  ∀ (𝒢₁ : GradedModPowers S₁ I₀ J) {r : ℕ} (gen : Fin r → S₁) (w : Fin r → Fin J → ℤ), (∀ i, gen i ∈ 𝒢₁.𝒜 (w i)) →
  Ideal.span (Set.range gen) ≤ I₀ →
  ∀ f g : SB →+* S₁, (∀ s, g s ∈ 𝒢₁.𝒜 0) → (∀ i, f (tB i) ∈ 𝒢₁.𝒜 0) →
    (∀ s, f s - g s ∈ Ideal.span (Set.range gen)) → ∀ s, f s ∈ 𝒢₁.𝒜 0

def MapEquationSubMemSpanMonomial : Prop := ∀ (p nB : ℕ) (SB S₁ : Type u) [CommRing SB] [CommRing S₁] (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB)
  (ψ Φ₁ : SB →+* S₁) (T : S₁) (bv : Fin nB → S₁),
  (∀ i, ψ (CB.coord i) = Φ₁ (CB.coord i) + Φ₁ (CB.logFactor i) * T * bv i) →
  (∀ s, ψ s - Φ₁ s ∈ Ideal.span (Set.range fun i => T * bv i)) →
  ψ (CB.definingEquation p) - Φ₁ (CB.definingEquation p) ∈ Ideal.span (Set.range fun i => Φ₁ (∏ j, CB.coord j ^ CB.α j) * T * bv i)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion
