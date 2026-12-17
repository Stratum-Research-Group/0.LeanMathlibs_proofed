import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRegularityDefs
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltEmbeddingProperty
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTauDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LiftExistenceDefs
section

open NNReal

universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ExistsFractionOffBoundary : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K')
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
  [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsEquivariantNormalCrossingsOpen p F₀ X' V Vp N →
  ∀ (cB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p F₀.π F₀.X) (R : Subalgebra k K'), R ∈ V → (1 : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R →
  (∀ a ∈ cB.A, algebraMap K K' a ∈ R) → ∀ h ∈ R,
    ∃ a ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v), ∃ s ∈ Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R s ∧ h = a / s

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ExistsWittLiftOfUntiltPoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → ∀ {n nB l : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB] [CommRing S₁] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
  (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C) (N : ℕ) (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (ξ : WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ →
  ∀ η₁ : S₁ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ, ∃ (τ : Fin n → O) (β : Fin nB → O) (J : S₁ →+* WittVector p O),
    (∀ i, J (G.ι₁ (C.coord i)) = WittVector.teichmuller p (τ i)) ∧ (∀ b, J (G.bv b) = WittVector.teichmuller p (β b)) ∧
    ∀ z, Ideal.Quotient.mk (Ideal.span {ξ}) (J z) = η₁ z

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ExistsTubePointOfChartLift : Prop := ∀ M : Submonoid ℤ, IsLocalization M k → ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Algebra K K']
  [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K')
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
  [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsEquivariantNormalCrossingsOpen p F₀ X' V Vp N →
  ∀ (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) V) (u : Ideal (c.S ⧸ Ideal.span {c.C.equation p})) [u.IsPrime]
    (R' : Subalgebra k K'), R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A → (∀ s, ((c.σ s : c.A) : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R' ↔ Ideal.Quotient.mk _ s ∈ u) →
    ∀ (j : c.S →+* WittVector p O) (τ : Fin c.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp c.C j τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (c.C.equation p)) →
      (∀ s, Vp.v (WittVector.constantCoeff (j s)) < 1 ↔ Ideal.Quotient.mk _ s ∈ u) →
      ∃ P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K', P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F V ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (AlgHom.id k K') P j τ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R'

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LiftExistenceDefs
