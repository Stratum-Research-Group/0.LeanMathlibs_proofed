import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryTubesChart
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterTransferToUntiltOfTubes
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueChartEqSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueChartInLocalRing
set_option synthInstance.maxHeartbeats 400000
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S')
  (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') {B LL : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] [IsIntegrallyClosed B] [Field LL]
  [Algebra B LL] [IsFractionRing B LL]
  (ψ : S' →+* B) (ιK : Kb →+* LL) (h0 : ∀ r : kb, ∃ b : B, ιK (algebraMap kb Kb r) = algebraMap B LL b)
  (hιK : ∀ (x : D.Rb) (s : D.S), D.ιb x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
  (Tb : Finset Kb) (fo : Kb) (hTB : ∀ f ∈ Tb, f / fo ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0) (Rb : Subalgebra kb Kb)
  (hR : Rb = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra D C' L ψ ιK h0 hιK Tb fo hTB)

include hR in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le_subring : Rb ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 := hR ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra_le D C' L ψ ιK h0 hιK Tb fo hTB

include hR in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.mem_nonUnits_iff {x : Kb} (hx : x ∈ Rb) :
    x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le_subring D C' L ψ ιK h0 hιK Tb fo hTB Rb hR hx⟩ ∈ maximalIdeal B := by
  subst hR
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn, Set.mem_ofPred_eq]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.isUnitIn_residueSubalgebra_iff D C' L ψ ιK h0 hιK Tb fo hTB hx, mem_maximalIdeal, mem_nonunits_iff]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

end

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residue_chart_le_local_ring_of_tubes (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hNk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb)
    (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.TiltCenterEmbedsInLocalizedQuotient V Λ kb := by
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH hz ιK hιK
  obtain ⟨hAC, hF1, hset, -, h1, -, h3⟩ := hH
  classical
  have hCU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimes V Λ kb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.centerTransferToUntilt_of_tubesChart_conditional V Λ kb hTC hF1
  have hpack := h1.1
  obtain ⟨hpk, -⟩ := id hpack
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hz', hreg, hrsp⟩⟩ := id hpk
  have : IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})))) := hreg
  have : IsIntegrallyClosed (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})))) := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have h0 : ∀ r : kb, ∃ b : Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))), ιK (algebraMap kb Kb r) = algebraMap _ _ b := fun r => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.algkb r)
    exact ⟨_, hιK (algebraMap kb D.Rb r) s (by rw [D.ιkb]; exact hs.symm)⟩
  obtain ⟨fo, hTB, -, -, -, hR0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_eq_residueSubalgebra V hAC hF1 hkb hBk hVk hNk hCU F Fb red D T Tb P τP R Rb hset C' L Lb
    A' σ' z δ f₀ hpack h3 hrsp ιK h0 hιK
  intro x hx
  exact ⟨_, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.algebraMap_integralSubalgebraHom ιK h0 ⟨x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le_subring D C' L _ ιK h0 hιK Tb fo hTB Rb hR0 hx⟩).symm,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.mem_nonUnits_iff D C' L _ ιK h0 hιK Tb fo hTB Rb hR0 hx⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueChartInLocalRing
