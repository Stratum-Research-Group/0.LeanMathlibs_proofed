import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.NormalizationLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.BlowupCenter
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartKernel
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.BlowupLocalRingInLocalization
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [CommRing kb]
  [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S']
  (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S')
  (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') {B LL : Type u} [CommRing B] [IsDomain B] [Field LL] [Algebra B LL] [IsFractionRing B LL]
  (ψ : S' →+* B) (ιK : K →+* LL) (h0 : ∀ r : Λ, ∃ b : B, ιK (algebraMap Λ K r) = algebraMap B LL b)
  (hι : Function.Surjective D.ι)
  (hιK : ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
  (j₂ : S' →+* WittVector p O)
  (θ : B →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j₂ (C'.equation p))) [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j₂ (C'.equation p)))]
  (T : Finset K) (fo : K) (hTB : ∀ f ∈ T, f / fo ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.normalizedBlowupChart_le_localization (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hCR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R) (hT : ∀ f ∈ T, f ∈ D.R) (hfoR : fo ∈ D.R)
    (hfoθ : θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSubalgebra_le_integralSubalgebra D C' L ψ ιK h0 hι hιK) ⟨fo, hfoR⟩)) ≠ 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.R (T : Set K) fo ≤ @_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Λ K _ _ _ D.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartKernel V D C' L ψ ιK h0 hι hιK j₂ θ) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPrime_chartKernel V D C' L ψ ιK h0 hι hιK j₂ θ
  have hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint (@_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Λ K _ _ _ D.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartKernel V D C' L ψ ιK h0 hι hιK j₂ θ)) := ⟨D.R, hCR, _, inferInstance, rfl⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.normalization_le _ _ ?_ (hB.pt hPt).2.1
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨f, hf, rfl⟩)
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.le_localizationAt _ _ hx
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff D.R _ _).2 ⟨⟨f, hT f hf⟩, ⟨fo, hfoR⟩, hfoθ, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing_le_localization [IsLocalRing B] [IsIntegrallyClosed B] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hCR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R) (hT : ∀ f ∈ T, f ∈ D.R)
    (hfoR : fo ∈ D.R)
    (hfoθ : θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSubalgebra_le_integralSubalgebra D C' L ψ ιK h0 hι hιK) ⟨fo, hfoR⟩)) ≠ 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.blowupLocalRing D C' L ψ ιK h0 hι hιK T fo hTB ≤ @_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Λ K _ _ _ D.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartKernel V D C' L ψ ιK h0 hι hιK j₂ θ) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPrime_chartKernel V D C' L ψ ιK h0 hι hιK j₂ θ
  have hbl := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.normalizedBlowupChart_le_localization V D C' L ψ ιK h0 hι hιK j₂ θ T fo hB hCR hT hfoR hfoθ
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff _ _ x).1 hx
  have hbS := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.normalizedBlowupChart_le_integralSubalgebra D C' L ψ ιK h0 hι hιK T fo hTB
  have hbu : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hbS b)) := by
    by_contra h
    exact hb ((mem_maximalIdeal _).2 h)
  obtain ⟨a', b', hb', hbe⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff D.R _ _).1 (hbl b.2)
  have hb0 : (b : K) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hb
  have hb'0 : (b' : K) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hb'
  have ha'e : (a' : K) = b * b' := by rw [hbe, div_mul_cancel₀ _ hb'0]
  have ha' : a' ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartKernel V D C' L ψ ιK h0 hι hιK j₂ θ := by
    intro h
    change θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSubalgebra_le_integralSubalgebra D C' L ψ ιK h0 hι hιK) a')) = 0 at h
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSubalgebra_le_integralSubalgebra D C' L ψ ιK h0 hι hιK) a') =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hbS b) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSubalgebra_le_integralSubalgebra D C' L ψ ιK h0 hι hιK) b') := by
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      simp [ha'e]
    rw [e, map_mul] at h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact (hbu.map θ).ne_zero h1
    · exact hb' h1
  have hinv : (b : K)⁻¹ ∈ @_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Λ K _ _ _ D.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartKernel V D C' L ψ ιK h0 hι hιK j₂ θ) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff D.R _ _).2 ⟨b', a', ha', by rw [ha'e]; field_simp⟩
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (hbl a.2) hinv

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.BlowupLocalRingInLocalization
