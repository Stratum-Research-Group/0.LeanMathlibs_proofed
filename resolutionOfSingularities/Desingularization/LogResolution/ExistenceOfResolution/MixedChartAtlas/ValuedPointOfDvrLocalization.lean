import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.AtPrime.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ValuedPointOfDvrLocalization
section

open NNReal

universe u w w' w''

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsValuedPointOfDvrLocalization (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V → ∀ (C : Type w) [CommRing C] [IsDomain C] [Algebra (ZMod p) C] [Algebra.EssFiniteType (ZMod p) C]
    (q : Ideal C) [q.IsPrime], IsDiscreteValuationRing (Localization.AtPrime q) →
    ∀ f ∈ q, f ∈ nonZeroDivisors C → ∃ φ : C →+* O, φ f ≠ 0 ∧ V.v (φ f) < 1 ∧
      ∀ d : C, (algebraMap C (Localization.AtPrime q) d ∈ Ideal.span {algebraMap C (Localization.AtPrime q) f} ↔
        φ d ∈ Ideal.span {φ f})

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ValuedPointOfDvrLocalization
