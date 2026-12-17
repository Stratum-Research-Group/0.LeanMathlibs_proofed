import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.BaseChartTransitionMatrix
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartTransition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionModPMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

variable (k : Type u) [CommRing k]

def ExistsBaseChartTransitionMatrix : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {mt : ℕ} (t : Fin mt → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
  (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O), 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N →
  ∀ (r₁ r₂ : ℕ) (R₁ R₂ R : Subalgebra k K') (D₁ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₁ R₁) (D₂ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₂ R₂),
    R ∈ spec D₁.c.A → R ∈ spec D₂.c.A → (1 : K') ∉ pullback X'.F.X X'.F.π R →
    ∃ (h : D₁.cB.S) (hA : D₁.cB.A) (Jb : Matrix (Fin D₂.cB.n) (Fin D₁.cB.n) D₁.cB.S) (mb : ℕ),
      Ideal.Quotient.mk _ h = reductionModPMonomial D₁.cB hA ∧ IsUnitIn R (algebraMap K K' (hA : K)) ∧
      IsBaseChartTransitionMatrix Vp t (IsScalarTower.toAlgHom k K K') D₁.cB D₂.cB h Jb mb N

def ExistsTransitionMatrixOfBaseTransition : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {mt : ℕ} (t : Fin mt → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
  (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O), 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N →
  ∀ (r₁ r₂ : ℕ) (R₁ R₂ R : Subalgebra k K') (D₁ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₁ R₁) (D₂ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₂ R₂),
    R ∈ spec D₁.c.A → R ∈ spec D₂.c.A → (1 : K') ∉ pullback X'.F.X X'.F.π R →
    ∀ (h : D₁.cB.S) (hA : D₁.cB.A) (Jb : Matrix (Fin D₂.cB.n) (Fin D₁.cB.n) D₁.cB.S) (mb : ℕ),
      Ideal.Quotient.mk _ h = reductionModPMonomial D₁.cB hA → IsUnitIn R (algebraMap K K' (hA : K)) →
      IsBaseChartTransitionMatrix Vp t (IsScalarTower.toAlgHom k K K') D₁.cB D₂.cB h Jb mb N →
    ∃ (d : D₁.c.S) (Jn : Matrix (Fin D₂.cB.n) (Fin D₁.cB.n) D₁.c.S) (m : ℕ) (w : Fin l → ℤ),
      d ∈ D₁.𝒢.𝒜 w ∧ (∃ a : D₁.c.A, Ideal.Quotient.mk _ d = reductionModPMonomial D₁.c a ∧ IsUnitIn R (a : K') ∧
        ∀ a₂ : D₂.c.A, ∃ (a₁ : D₁.c.A) (e : ℕ), (a₂ : K') * (a : K') ^ e = (a₁ : K')) ∧
      (∀ i j, Jn i j ∈ D₁.𝒢.𝒜 (m • w)) ∧ IsBaseTransitionMatrix D₁ D₂ d Jn m

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
