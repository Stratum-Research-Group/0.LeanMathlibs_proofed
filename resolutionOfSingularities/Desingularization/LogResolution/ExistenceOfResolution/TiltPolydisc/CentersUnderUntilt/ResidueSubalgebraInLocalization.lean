import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.KernelIdeal
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.NormalizationLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueSubalgebraInLocalization
section
section
open IsLocalRing
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [IsDomain O]
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] [FaithfulSMul kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
  {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S')
  (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') {B LL : Type u} [CommRing B] [IsDomain B] [Field LL] [Algebra B LL] [IsFractionRing B LL]
  (ψ : S' →+* B) (ιK : Kb →+* LL) (h0 : ∀ r : kb, ∃ b : B, ιK (algebraMap kb Kb r) = algebraMap B LL b)
  (hιK : ∀ (x : D.Rb) (s : D.S), D.ιb x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
  (θ : B →+* O) (Tb : Finset Kb) (fo : Kb) (hTB : ∀ f ∈ Tb, f / fo ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.normalizedBlowupChart_le_localization (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hCR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb) (hT : ∀ f ∈ Tb, f ∈ D.Rb) (hfoR : fo ∈ D.Rb)
    (hfoθ : θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK) ⟨fo, hfoR⟩)) ≠ 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.Rb (Tb : Set Kb) fo ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.kernelIdeal D C' L ψ ιK h0 hιK θ) := by
  have hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.kernelIdeal D C' L ψ ιK h0 hιK θ)) := ⟨D.Rb, hCR, _, inferInstance, rfl⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.normalization_le _ _ ?_ (hB.pt hPt).2.1
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨f, hf, rfl⟩)
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.le_localizationAt _ _ hx
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff D.Rb _ _).2 ⟨⟨f, hT f hf⟩, ⟨fo, hfoR⟩, hfoθ, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra_le_localization [IsLocalRing B] [IsIntegrallyClosed B] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hCR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb) (hT : ∀ f ∈ Tb, f ∈ D.Rb)
    (hfoR : fo ∈ D.Rb)
    (hfoθ : θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK) ⟨fo, hfoR⟩)) ≠ 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra D C' L ψ ιK h0 hιK Tb fo hTB ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.kernelIdeal D C' L ψ ιK h0 hιK θ) := by
  have hbl := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.normalizedBlowupChart_le_localization D C' L ψ ιK h0 hιK θ Tb fo hB hCR hT hfoR hfoθ
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff _ _ x).1 hx
  have hbS := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.normalizedBlowupChart_le D C' L ψ ιK h0 hιK Tb fo hTB
  have hbu : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hbS b)) := by
    by_contra h; exact hb ((mem_maximalIdeal _).2 h)
  obtain ⟨a', b', hb', hbe⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff D.Rb _ _).1 (hbl b.2)
  have hb'0 : (b' : Kb) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hb'
  have ha'e : (a' : Kb) = b * b' := by rw [hbe, div_mul_cancel₀ _ hb'0]
  have ha' : a' ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.kernelIdeal D C' L ψ ιK h0 hιK θ := by
    intro h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.mem_kernelIdeal] at h
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK) a') =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hbS b) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK) b') := by
      rw [← map_mul]; congr 1; apply Subtype.ext; simp [ha'e]
    rw [e, map_mul] at h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact (hbu.map θ).ne_zero h1
    · exact hb' h1
  have hinv : (b : Kb)⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.kernelIdeal D C' L ψ ιK h0 hιK θ) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff D.Rb _ _).2 ⟨b', a', ha', by rw [ha'e]; field_simp⟩
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (hbl a.2) hinv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_valuation_of_mem_residueSubalgebra [IsLocalRing B] [IsIntegrallyClosed B] (τ : S' →+* O) (hθ : ∀ y, θ (ψ y) = τ y)
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hCR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb) (hT : ∀ f ∈ Tb, f ∈ D.Rb) (hfoR : fo ∈ D.Rb)
    (hfoθ : θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK) ⟨fo, hfoR⟩)) ≠ 0)
    (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (hQ : D.IsChartTiltOf V τQ (τ.comp L.Φ)) {x : Kb} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra D C' L ψ ιK h0 hιK Tb fo hTB) :
    x ∈ τQ.R ∧ τQ.seminorm x = V.v (θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra_le D C' L ψ ιK h0 hιK Tb fo hTB hx⟩)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_valuation_of_mem_localization V D C' L ψ ιK h0 hιK θ τ hθ τQ hQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra_le_localization D C' L ψ ιK h0 hιK θ Tb fo hTB hB hCR hT hfoR hfoθ hx) _

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueSubalgebraInLocalization
