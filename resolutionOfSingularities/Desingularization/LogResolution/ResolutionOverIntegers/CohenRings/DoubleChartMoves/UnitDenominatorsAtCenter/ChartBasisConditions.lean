import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.BaseMovesAndIdentityPrinciple
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.TorusVarietyWithBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorsorProductCharts
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartPointExtension

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def MemSpanOfPointsOnChartLocalRing (Vp : PerfectCompleteValuation p O) (kb : Type u) [Field kb] [CharP kb p] : Prop :=
  ∀ (KY : Type u) [Field KY] [Algebra kb KY] (A R : Subalgebra kb KY), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A → R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A →
  ∀ {ι : Type} [Fintype ι] (x : ι → R) (α : ι → ℕ), (∀ i, Prime (x i) ∨ IsUnit (x i)) →
  ∀ c : R, (∀ φ : R →+* O, φ (∏ i, x i ^ α i) ≠ 0 → Vp.v (φ (∏ i, x i ^ α i)) < 1 →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple.IsDVRLike Vp φ (∏ i, x i ^ α i) (∑ i, α i) → φ c ∈ Ideal.span {φ (∏ i, x i ^ α i)}) →
    c ∈ Ideal.span {∏ i, x i ^ α i}

def CommonPointGeneralizes (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (kb KY : Type u) [Field kb] [Field KY] [Algebra kb KY] (A₁ A₂ R : Subalgebra kb KY), A₁ ≤ R → A₂ ≤ R →
    R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A₁ → R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A₂ → ∀ φ : R →+* O,
    ∃ (R'' : Subalgebra kb KY) (h : R ≤ R'') (φ'' : R'' →+* O), R'' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A₁ ∧ R'' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A₂ ∧
      φ''.comp (Subalgebra.inclusion h).toRingHom = φ ∧
      ∀ x : R, Vp.v (φ x) = 1 → IsUnit (Subalgebra.inclusion h x)

def IsUnitOfIsUnitConstantCoeff (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] : Prop :=
  ∀ w : WittVector p O, IsUnit (WittVector.constantCoeff w) → IsUnit w

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartPointExtension
