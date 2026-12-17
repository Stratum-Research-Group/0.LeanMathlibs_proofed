import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

def DimAddPDegreeEq (p : ℕ) [Fact p.Prime] {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (R : Subalgebra Λ K) (δ : ℕ) :
    Prop :=
  ∃ (_ : IsLocalRing R) (_ : CharP (IsLocalRing.ResidueField R) p) (d : ℕ) (b : Fin d → IsLocalRing.ResidueField R),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b ∧ ringKrullDim R + (d : WithBot ℕ∞) = (δ : WithBot ℕ∞)

def ExistsStrictChartWithDimension (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t) (W U : PointSpace Λ K) (R : Subalgebra Λ K),
    F.IsBlowupModel W → IsOpenSubspace U W → R ∈ U → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R → (1 : K) ∉ pullback F.X F.π R →
    ∃ c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) U, R ∈ spec c.A ∧
      ∀ R' ∈ spec c.A, (1 : K) ∉ pullback F.X F.π R' → DimAddPDegreeEq p R' c.n

def ExistsStrictChartOfNatCastNeZero (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t) (W U : PointSpace Λ K) (R : Subalgebra Λ K),
    (p : K) ≠ 0 → F.IsBlowupModel W → IsOpenSubspace U W → R ∈ U → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R → (1 : K) ∉ pullback F.X F.π R →
    ∃ c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) U, R ∈ spec c.A ∧
      ∀ R' ∈ spec c.A, (1 : K) ∉ pullback F.X F.π R' → DimAddPDegreeEq p R' c.n

def ExistsGradedStrictChart (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (W U : PointSpace Λ K) (R : Subalgebra Λ K),
    F.IsBlowupModel W → IsOpenSubspace U W → F.G.IsCoveredByHomogeneousCharts U → R ∈ U → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R →
    (1 : K) ∉ pullback F.X F.π R →
    ∃ c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U, R ∈ spec c.A ∧ F.G.IsHomogeneous c.A ∧
      ∃ 𝒢 : GradedChart (p := F.p) c.C j, (∀ i ∈ c.C.xs, ((c.xA i : c.A) : K) ∈ F.G.pc (𝒢.wt i)) ∧
        (∀ (l : Fin j → ℤ) (a : c.A), (a : K) ∈ F.G.pc l → ∃ s ∈ 𝒢.𝒜 l, Ideal.Quotient.mk _ s = c.fch.ι a) ∧
        ∀ (l : Fin j → ℤ), ∀ s ∈ 𝒢.𝒜 l, ∀ M : ℕ, ∃ a : c.A, (a : K) ∈ F.G.pc l ∧
          ∃ y : c.S, Ideal.Quotient.mk _ s - c.fch.ι a = Ideal.Quotient.mk _ (c.C.monomial ^ M * y)

def ExistsGradedStrictChartWithDimension (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t) (W U : PointSpace Λ K) (R : Subalgebra Λ K),
    F.IsBlowupModel W → IsOpenSubspace U W → F.G.IsCoveredByHomogeneousCharts U → R ∈ U → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R →
    (1 : K) ∉ pullback F.X F.π R →
    ∃ c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) U, R ∈ spec c.A ∧ F.G.IsHomogeneous c.A ∧
      (∀ R' ∈ spec c.A, (1 : K) ∉ pullback F.X F.π R' → DimAddPDegreeEq p R' c.n) ∧
      ∃ 𝒢 : GradedChart (p := p) c.C j, (∀ i ∈ c.C.xs, ((c.xA i : c.A) : K) ∈ F.G.pc (𝒢.wt i)) ∧
        (∀ (l : Fin j → ℤ) (a : c.A), (a : K) ∈ F.G.pc l → ∃ s ∈ 𝒢.𝒜 l, Ideal.Quotient.mk _ s = c.fch.ι a) ∧
        ∀ (l : Fin j → ℤ), ∀ s ∈ 𝒢.𝒜 l, ∀ M : ℕ, ∃ a : c.A, (a : K) ∈ F.G.pc l ∧
          ∃ y : c.S, Ideal.Quotient.mk _ s - c.fch.ι a = Ideal.Quotient.mk _ (c.C.monomial ^ M * y)

def ExistsGradedStrictChartOfNatCastNeZero (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t) (W U : PointSpace Λ K) (R : Subalgebra Λ K),
    (p : K) ≠ 0 → F.IsBlowupModel W → IsOpenSubspace U W → F.G.IsCoveredByHomogeneousCharts U → R ∈ U → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R →
    (1 : K) ∉ pullback F.X F.π R →
    ∃ c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) U, R ∈ spec c.A ∧ F.G.IsHomogeneous c.A ∧
      (∀ R' ∈ spec c.A, (1 : K) ∉ pullback F.X F.π R' → DimAddPDegreeEq p R' c.n) ∧
      ∃ 𝒢 : GradedChart (p := p) c.C j, (∀ i ∈ c.C.xs, ((c.xA i : c.A) : K) ∈ F.G.pc (𝒢.wt i)) ∧
        (∀ (l : Fin j → ℤ) (a : c.A), (a : K) ∈ F.G.pc l → ∃ s ∈ 𝒢.𝒜 l, Ideal.Quotient.mk _ s = c.fch.ι a) ∧
        ∀ (l : Fin j → ℤ), ∀ s ∈ 𝒢.𝒜 l, ∀ M : ℕ, ∃ a : c.A, (a : K) ∈ F.G.pc l ∧
          ∃ y : c.S, Ideal.Quotient.mk _ s - c.fch.ι a = Ideal.Quotient.mk _ (c.C.monomial ^ M * y)

def ExistsLogLiftAtBoundaryPoint (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (U U' : PointSpace Λ K)
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U) (c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U') (R R' : Subalgebra Λ K),
    R ∈ spec c.A → R' ∈ spec c'.A → R ≤ R' → (∀ x ∈ R, x ∈ R' → (IsUnitIn R' x → IsUnitIn R x)) →
    c.A ≤ R' → (1 : K) ∉ pullback F.X F.π R' →
    (∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K), w ∈ R' ∧ IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ((c.xA i : c.A) : K) = (∏ l, ((c'.xA l : c'.A) : K) ^ a l) * w) →
    ∃ (c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart F.p (pullback F.X F.π) U') (L : LogLift F.p c.C c''.C) (hle : c.A ≤ c''.A),
      R' ∈ spec c''.A ∧ ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
        Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι (Subalgebra.inclusion hle a)

def ChartDimAddPDegreeEq (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K], (p : K) ≠ 0 →
  ∀ (π : IdealSheaf Λ K) (U : PointSpace Λ K) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (R : Subalgebra Λ K), R ∈ spec c.A → (1 : K) ∉ π R →
    DimAddPDegreeEq p R c.n

def ChartDimAddPDegreeEqOnCenter (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop := ChartDimAddPDegreeEq Λ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
