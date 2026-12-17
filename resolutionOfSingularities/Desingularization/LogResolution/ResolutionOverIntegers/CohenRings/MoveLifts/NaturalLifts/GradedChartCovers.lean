import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedLocalExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

structure GradedChartAtPoint (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K')
    (R : Subalgebra Λ K') extends Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R where
  hΦ0 : ∀ sB, B.L.Φ sB ∈ 𝒢.𝒜 0
  mono : IsMonomialBaseLift B
  xsR : ∀ i ∈ c.C.xs, ((c.xA i : c.A) : K') ∈ nonUnitsIn R
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def GradedChartsCoverBoundary : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  1 ≤ N → IsBase F₀.toEquivariantBoundaryVariety (some N) → StandingHypotheses p F₀ X' V Vp N →
  ∀ R ∈ V, (1 : K') ∉ pullback X'.F.X X'.F.π R → Nonempty (GradedChartAtPoint p F₀ X' V R)

def ExistsGradedNaturalPrelift : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (R : Subalgebra Λ K') (D : GradedChartAtPoint p F₀ X' V R), 1 ≤ N →
  ∃ (S₁ : Type u) (_ : CommRing S₁) (G : NaturalPolydiscAlgebra p D.B N S₁)
    (𝒢₁ : GradedModPowers S₁ (Ideal.span {(p : S₁), G.ι₁ D.c.C.monomial}) l),
    (∀ l' s, s ∈ D.𝒢.𝒜 l' → G.ι₁ s ∈ 𝒢₁.𝒜 l') ∧ (∀ i, G.bv i ∈ 𝒢₁.𝒜 0) ∧ (∀ sB, G.ψ sB ∈ 𝒢₁.𝒜 0) ∧
      G.FFn ∈ 𝒢₁.𝒜 0

def ExistsFractionWithBoundaryDenominator : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandingHypotheses p F₀ X' V Vp N → ∀ (cB : ZariskiChart p F₀.π F₀.X) (R : Subalgebra Λ K'), R ∈ V →
  (1 : K') ∉ pullback X'.F.X X'.F.π R → (∀ a ∈ cB.A, algebraMap K K' a ∈ R) → ∀ h ∈ R,
    ∃ a ∈ Algebra.adjoin Λ ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
    ∃ s ∈ Algebra.adjoin Λ ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v),
      s ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R ∧ h = a / s ∧
      ∀ l', h ∈ X'.F.G.pc l' → ∃ ls, a ∈ X'.F.G.pc (l' + ls) ∧ s ∈ X'.F.G.pc ls

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
