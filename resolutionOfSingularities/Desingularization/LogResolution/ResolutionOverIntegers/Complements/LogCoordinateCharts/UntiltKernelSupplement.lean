import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.UntiltKernel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.WittVector.Frobenius
namespace Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.UntiltKernelSupplement
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {ξ : WittVector p O} (R : Subalgebra Λ K) (e0 : R →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ)]

variable [Algebra Λ (WittVector p O)]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
variable {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (j : c.S →+* WittVector p O)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.quotientToUntiltRing : c.S ⧸ RingHom.ker c.σ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j (c.C.equation p)) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp j) (by
    intro a ha
    rw [c.ker] at ha
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    show Ideal.Quotient.mk _ (j (d * c.C.equation p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.subalgebraToUntiltRing : c.A →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j (c.C.equation p)) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.quotientToUntiltRing V c j).comp (RingHom.quotientKerEquivOfSurjective c.surj).symm.toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.subalgebraToUntiltRing_presentation (s : c.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.subalgebraToUntiltRing V c j (c.σ s) = Ideal.Quotient.mk _ (j s) := by
  have h : (RingHom.quotientKerEquivOfSurjective c.surj) (Ideal.Quotient.mk _ s) = c.σ s := rfl
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.subalgebraToUntiltRing
  rw [RingHom.comp_apply, ← h]
  erw [RingEquiv.symm_apply_apply]
  rfl

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.UntiltKernelSupplement
