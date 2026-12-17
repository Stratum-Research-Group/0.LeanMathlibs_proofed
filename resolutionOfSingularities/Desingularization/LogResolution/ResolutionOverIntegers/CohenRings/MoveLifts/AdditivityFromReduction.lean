import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.FiniteType
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u w

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsPointOfDvrLocalization (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ → ∀ (C : Type w) [CommRing C] [IsDomain C] [Algebra κ C] [Algebra.EssFiniteType κ C]
    (q : Ideal C) [q.IsPrime], IsDiscreteValuationRing (Localization.AtPrime q) →
    ∀ f ∈ q, f ∈ nonZeroDivisors C → ∃ φ : C →+* O, φ f ≠ 0 ∧ V.v (φ f) < 1 ∧
      ∀ d : C, (algebraMap C (Localization.AtPrime q) d ∈ Ideal.span {algebraMap C (Localization.AtPrime q) f} ↔
        φ d ∈ Ideal.span {φ f})

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
