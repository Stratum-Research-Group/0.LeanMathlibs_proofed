import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.SpanInRadical
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
namespace NumeratorDenominatorIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

def numPowIdeal (F : EquivariantBoundaryVariety k K j) (m : RationalPowerRatio F) : IdealSheaf k K := pullback F.X (idealPow m.num.J m.den.D)

def denPowIdeal (F : EquivariantBoundaryVariety k K j) (m : RationalPowerRatio F) : IdealSheaf k K := pullback F.X (idealPow m.den.J m.num.D)

def numPowAddDenPowIdeal (F : EquivariantBoundaryVariety k K j) (m : RationalPowerRatio F) : IdealSheaf k K := idealAdd (numPowIdeal F m) (denPowIdeal F m)

def HasMonomialGeneratorsNumDen (F : EquivariantBoundaryVariety k K j) (U : PointSpace k K) (m : RationalPowerRatio F) : Prop :=
  ∀ R ∈ U, (∃ m₁ ∈ boundaryMonoid (pullback F.X F.π) R, pullback F.X (idealPow m.num.J m.den.D) R = spanIn R {m₁}) ∧
    ∃ m₂ ∈ boundaryMonoid (pullback F.X F.π) R, pullback F.X (idealPow m.den.J m.num.D) R = spanIn R {m₂}

variable [FaithfulSMul k K]

theorem numPowIdeal_subset_numPowAddDenPowIdeal (F : EquivariantBoundaryVariety k K j) (m : RationalPowerRatio F) (R : Subalgebra k K) : numPowIdeal F m R ⊆ numPowAddDenPowIdeal F m R :=
  fun _ hf => subset_spanIn (Or.inl hf)

end
end NumeratorDenominatorIdeals
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
