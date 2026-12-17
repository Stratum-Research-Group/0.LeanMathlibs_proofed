import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ZariskiChartLogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsSamePoint {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {π : IdealSheaf Λ K} {U U₀ : PointSpace Λ K}
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (c₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U₀) (j : c.S →+* WittVector p O)
    (j₀ : c₀.S →+* WittVector p O) : Prop :=
  Ideal.span {j (c.C.definingEquation p)} = Ideal.span {j₀ (c₀.C.definingEquation p)} ∧
  ∀ (a : c.A) (a₀ : c₀.A) (s : c.S) (s₀ : c₀.S), (a : K) = (a₀ : K) → Ideal.Quotient.mk _ s = c.fch.ι a →
    Ideal.Quotient.mk _ s₀ = c₀.fch.ι a₀ → j s - j₀ s₀ ∈ Ideal.span {j (c.C.definingEquation p)}

def IsCentredAt (V : PerfectCompleteValuation p O) {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {π : IdealSheaf Λ K}
    {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (j : c.S →+* WittVector p O) (R : Subalgebra Λ K) : Prop :=
  ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
    (V.v (WittVector.constantCoeff (j s)) < 1 ↔ (a : K) ∈ nonUnitsIn R)

def IsSamePointOnFractions {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {π : IdealSheaf Λ K} {U U₀ : PointSpace Λ K}
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (c₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U₀) (j : c.S →+* WittVector p O)
    (j₀ : c₀.S →+* WittVector p O) : Prop :=
  Ideal.span {j (c.C.definingEquation p)} = Ideal.span {j₀ (c₀.C.definingEquation p)} ∧
  ∀ (a a₂ : c.A) (a₀ a₀' : c₀.A) (s s₂ : c.S) (s₀ s₀' : c₀.S),
    (a : K) * (a₀' : K) = (a₂ : K) * (a₀ : K) →
    Ideal.Quotient.mk _ s = c.fch.ι a → Ideal.Quotient.mk _ s₂ = c.fch.ι a₂ →
    Ideal.Quotient.mk _ s₀ = c₀.fch.ι a₀ → Ideal.Quotient.mk _ s₀' = c₀.fch.ι a₀' →
    j s * j₀ s₀' - j s₂ * j₀ s₀ ∈ Ideal.span {j (c.C.definingEquation p)}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
