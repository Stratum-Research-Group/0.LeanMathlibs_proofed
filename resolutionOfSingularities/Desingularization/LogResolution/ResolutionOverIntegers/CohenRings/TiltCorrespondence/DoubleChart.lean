import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltNormComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fractionNorm (V : PerfectCompleteValuation p O) (z : FractionRing O) : ℝ≥0 :=
  V.v (IsLocalization.sec (nonZeroDivisors O) z).1 / V.v ((IsLocalization.sec (nonZeroDivisors O) z).2 : O)

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint (V : PerfectCompleteValuation p O) (kb Kb : Type u) [CommRing kb] [Field Kb] [Algebra kb Kb] where
  R : Subalgebra kb Kb
  η : R →+* FractionRing O
  ker : ∀ x : R, η x = 0 ↔ ¬ IsUnitIn R (x : Kb)

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm {V : PerfectCompleteValuation p O} {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (τ : TiltPoint V kb Kb) (f : Kb) : ℝ :=
  if h : f ∈ τ.R then (fractionNorm V (τ.η ⟨f, h⟩) : ℝ) else 0

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.LiesOver {V : PerfectCompleteValuation p O} {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (τ : TiltPoint V kb Kb) (w : LocalSeminorm kb Kb) : Prop :=
  w.R = τ.R ∧ ∀ f, w.v f = τ.seminorm f

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChart (Λ K kb Kb : Type u) [CommRing Λ] [CommRing kb] [Field K] [Algebra Λ K] [Field Kb] [Algebra kb Kb] where
  n : ℕ
  S : Type u
  instCommRing : CommRing S
  C : @Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S instCommRing
  R : Subalgebra Λ K
  Rb : Subalgebra kb Kb
  ι : @RingHom S R instCommRing.toNonAssocSemiring _
  ιb : @RingHom S Rb instCommRing.toNonAssocSemiring _
  untiltMap_relation_eq_zero : ι (@Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation p n S instCommRing C) = 0
  modπ : ∀ m : ℕ, Function.Surjective ((Ideal.Quotient.mk (Ideal.span {ι (∏ i, (@Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.coord p n S instCommRing C i) ^ C.α i)} ^ m)).comp ι) ∧
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span {ι (∏ i, (@Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.coord p n S instCommRing C i) ^ C.α i)} ^ m)).comp ι) =
      @Ideal.span S instCommRing.toSemiring {@Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation p n S instCommRing C, (∏ i, (@Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.coord p n S instCommRing C i) ^ C.α i) ^ m}
  modπb : ∀ m : ℕ, Function.Surjective ((Ideal.Quotient.mk (Ideal.span {ιb (∏ i, (@Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.coord p n S instCommRing C i) ^ C.α i)} ^ m)).comp ιb) ∧
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span {ιb (∏ i, (@Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.coord p n S instCommRing C i) ^ C.α i)} ^ m)).comp ιb) =
      @Ideal.span S instCommRing.toSemiring {(p : S), (∏ i, (@Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.coord p n S instCommRing C i) ^ C.α i) ^ m}

attribute [instance] Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChart.instCommRing

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
