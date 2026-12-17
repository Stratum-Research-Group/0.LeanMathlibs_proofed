import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.TiltOfValue
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.SameValueTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentMonomialSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentMonomialSpanSupplement
open scoped BigOperators
open NNReal
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.eval_eq_zero_of_mem_spanIn {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {R : Subalgebra k K'} (hRP : R ≤ P.R) {S : Set K'} (hSR : S ⊆ R)
    (hS : ∀ s (h : s ∈ P.R), s ∈ S → P.η ⟨s, h⟩ = 0) {x : K'} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S) :
    ∃ h : x ∈ P.R, P.η ⟨x, h⟩ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hRP (hSR hx), hS x _ hx⟩
  | zero => exact ⟨zero_mem _, by rw [show (⟨0, zero_mem _⟩ : P.R) = 0 from rfl, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨add_mem hx1 hy1, ?_⟩
    rw [show (⟨x + y, add_mem hx1 hy1⟩ : P.R) = ⟨x, hx1⟩ + ⟨y, hy1⟩ from rfl, map_add, hx2, hy2, add_zero]
  | smul r x _ hx =>
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨mul_mem (hRP r.2) hx1, ?_⟩
    rw [show (⟨r • x, mul_mem (hRP r.2) hx1⟩ : P.R) = ⟨(r : K'), hRP r.2⟩ * ⟨x, hx1⟩ from rfl, map_mul, hx2,
      mul_zero]

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentMonomialSpanSupplement
