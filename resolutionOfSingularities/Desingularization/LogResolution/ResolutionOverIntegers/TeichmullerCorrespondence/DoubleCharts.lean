import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximation
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def fractionFieldNorm (V : PerfectCompleteValuation p O) (z : FractionRing O) : ℝ≥0 :=
  V.v (IsLocalization.sec (nonZeroDivisors O) z).1 / V.v ((IsLocalization.sec (nonZeroDivisors O) z).2 : O)

structure TiltPoint (V : PerfectCompleteValuation p O) (kb Kb : Type u) [CommRing kb] [Field Kb] [Algebra kb Kb] where
  R : Subalgebra kb Kb
  η : R →+* FractionRing O
  ker : ∀ x : R, η x = 0 ↔ ¬ IsUnitIn R (x : Kb)

open Classical in
noncomputable def TiltPoint.seminorm {V : PerfectCompleteValuation p O} {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (τ : TiltPoint V kb Kb) (f : Kb) : ℝ :=
  if h : f ∈ τ.R then (fractionFieldNorm V (τ.η ⟨f, h⟩) : ℝ) else 0

def TiltPoint.LiesOver {V : PerfectCompleteValuation p O} {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (τ : TiltPoint V kb Kb) (w : LocalSeminorm kb Kb) : Prop :=
  w.R = τ.R ∧ ∀ f, w.v f = τ.seminorm f

structure DoubleChart (Λ K kb Kb : Type u) [CommRing Λ] [CommRing kb] [Field K] [Algebra Λ K] [Field Kb] [Algebra kb Kb] where
  n : ℕ
  S : Type u
  instCommRingCarrier : CommRing S
  C : @LogChart n S instCommRingCarrier
  R : Subalgebra Λ K
  Rb : Subalgebra kb Kb
  ι : @RingHom S R instCommRingCarrier.toNonAssocSemiring _
  ιb : @RingHom S Rb instCommRingCarrier.toNonAssocSemiring _
  toUntilt_equation_eq_zero : ι (@LogChart.equation n S instCommRingCarrier p C) = 0
  modπ : ∀ m : ℕ, Function.Surjective ((Ideal.Quotient.mk (Ideal.span {ι (∏ i, (@LogChart.coord n S instCommRingCarrier C i) ^ C.α i)} ^ m)).comp ι) ∧
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span {ι (∏ i, (@LogChart.coord n S instCommRingCarrier C i) ^ C.α i)} ^ m)).comp ι) =
      @Ideal.span S instCommRingCarrier.toSemiring {@LogChart.equation n S instCommRingCarrier p C, (∏ i, (@LogChart.coord n S instCommRingCarrier C i) ^ C.α i) ^ m}
  modπb : ∀ m : ℕ, Function.Surjective ((Ideal.Quotient.mk (Ideal.span {ιb (∏ i, (@LogChart.coord n S instCommRingCarrier C i) ^ C.α i)} ^ m)).comp ιb) ∧
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span {ιb (∏ i, (@LogChart.coord n S instCommRingCarrier C i) ^ C.α i)} ^ m)).comp ιb) =
      @Ideal.span S instCommRingCarrier.toSemiring {(p : S), (∏ i, (@LogChart.coord n S instCommRingCarrier C i) ^ C.α i) ^ m}

attribute [instance] DoubleChart.instCommRingCarrier

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
