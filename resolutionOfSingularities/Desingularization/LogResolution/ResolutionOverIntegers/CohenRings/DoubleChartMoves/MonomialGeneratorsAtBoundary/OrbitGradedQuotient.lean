import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.ReadingHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.WeightIdealNormPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.MoveLiftPredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase weightIdeal)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts (monomials)

universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

structure OrbitGradedQuotient {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N j : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K'} {V : PointSpace Λ K'}
    {R : Subalgebra Λ K'} (D : NaturalChartAtPoint p F₀ N X' V R) (M₀ : ℕ) where
  A : Type u
  [ring : CommRing A]
  [noeth : IsNoetherianRing A]
  𝒜 : ℤ → AddSubgroup A
  [gr : GradedRing 𝒜]
  q : D.S₁ →+* A
  u : D.S₁
  hu : IsZeroSectionUnitAt p D u
  hloc : ∀ a : A, ∃ (y : D.S₁) (n : ℕ), q y = a * q u ^ n
  hker : ∀ y, q y = 0 → ∃ n : ℕ, y * u ^ n ∈ Ideal.span {D.G.ι₁ D.c.C.monomial ^ M₀, D.G.FFn}
  X : Finset A
  ν : Aˣ
  d : ℕ
  hX : ∀ x ∈ X, ∃ i, x ∈ 𝒜 i
  hd : 1 ≤ d
  hν : (ν : A) ∈ 𝒜 d
  hres : ∀ (i : ℤ) (c : A), c ∈ 𝒜 i → ∃ (k : ℤ) (c₀ : A), c₀ ∈ 𝒜 0 ∧
    c - c₀ * ((ν ^ k : Aˣ) : A) ∈ Ideal.span (X : Set A)
  hEX : ∀ (y : D.S₁) (n : ℕ), q y - q u ^ n ∈ Ideal.span (X : Set A) → IsZeroSectionUnitAt p D y
  hmono : ∀ l : ℤ, ∀ μ ∈ monomials X ν, μ ∈ 𝒜 l →
    ∃ g ∈ Ideal.span (lastWeightGenerators p D l), ∃ c, IsZeroSectionUnitAt p D c ∧ q g = μ * q c
  hread : ∀ (w : Fin (j + 1) → ℤ) (a : D.c.S) (z : D.S₁) (m : ℕ), a ∈ D.𝒢.𝒜 w →
    D.G.tS a * D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) D.G.g) ^ m -
      D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) z) ∈ (adicIdeal p D.G.toNaturalPolydiscAlgebra).map D.G.φ ^ M₀ → q z ∈ 𝒜 (w (Fin.last j))
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsOrbitGradedAtBoundary : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K')
  (V : PointSpace Λ K') (r : ℕ), IsBaseWithPositiveLevel p F₀ N → 1 ≤ r →
  X'.F.G.IsCoveredByHomogeneousCharts V → (∀ R ∈ V, ∃ (d : Fin j → ℤ) (u : K'), u ∈ X'.F.G.pc (Fin.snoc d (r : ℤ)) ∧ IsUnitIn R u) →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  MonicPolynomialsHaveRoots Vp → BoundedSeminormsArePullbacks Vp κ → StandingHypotheses p F₀ X' V Vp N →
  ∀ R ∈ V, (1 : K') ∉ pullback X'.F.X X'.F.π R → ∃ D : NaturalChartAtPoint p F₀ N X' V R, ∀ M₀, 1 ≤ M₀ → Nonempty (OrbitGradedQuotient p D M₀)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
