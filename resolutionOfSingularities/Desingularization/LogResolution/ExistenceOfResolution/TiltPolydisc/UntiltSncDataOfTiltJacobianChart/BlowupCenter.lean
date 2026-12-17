import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartKernel
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ValuationOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.BlowupCenter
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S')
  (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') {B LL : Type u} [CommRing B] [IsDomain B] [Field LL] [Algebra B LL] [IsFractionRing B LL]
  (ψ : S' →+* B) (ιK : K →+* LL) (h0 : ∀ r : Λ, ∃ b : B, ιK (algebraMap Λ K r) = algebraMap B LL b)
  (hι : Function.Surjective D.ι)
  (hιK : ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
  (T : Finset K) (fo : K) (hTB : ∀ f ∈ T, f / fo ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0)

include hι hιK hTB in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.adjoin_le_integralSubalgebra : Algebra.adjoin Λ ((D.R : Set K) ∪ (fun f => f / fo) '' (T : Set K)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨f, hf, rfl⟩)
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSubalgebra_le_integralSubalgebra D C' L ψ ιK h0 hι hιK hx
  · exact hTB f hf

include hι hιK hTB in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.normalizedBlowupChart_le_integralSubalgebra [IsIntegrallyClosed B] : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) fo ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.normalization_le_integralSubalgebra ιK h0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.adjoin_le_integralSubalgebra D C' L ψ ιK h0 hι hιK T fo hTB)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupCentre [IsIntegrallyClosed B] [IsLocalRing B] : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) fo) :=
  (maximalIdeal B).comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0).comp (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.normalizedBlowupChart_le_integralSubalgebra D C' L ψ ιK h0 hι hιK T fo hTB)).toRingHom)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPrime_blowupCentre [IsIntegrallyClosed B] [IsLocalRing B] : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupCentre D C' L ψ ιK h0 hι hιK T fo hTB).IsPrime :=
  Ideal.comap_isPrime _ _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing [IsIntegrallyClosed B] [IsLocalRing B] : Subalgebra Λ K := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) fo) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupCentre D C' L ψ ιK h0 hι hιK T fo hTB)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing_le_integralSubalgebra [IsIntegrallyClosed B] [IsLocalRing B] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing D C' L ψ ιK h0 hι hιK T fo hTB ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizationAt_le_integralSubalgebra ιK h0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.normalizedBlowupChart_le_integralSubalgebra D C' L ψ ιK h0 hι hιK T fo hTB)

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.BlowupCenter
