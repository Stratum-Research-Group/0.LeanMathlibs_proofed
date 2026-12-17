import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.KernelIdeal
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.LocalizedReduction
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueChartEqSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueChartInLocalRing
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueSubalgebraInLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.TiltPointLinearity
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.ResidueCompatibility
set_option synthInstance.maxHeartbeats 400000
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.partner_residue_compatible (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) {Λ K kb Kb : Type u} [CommRing Λ]
    [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a)
    (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hNk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) (hCU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimes V Λ kb)
    {jj : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R : Subalgebra Λ K) (Rb : Subalgebra kb Kb)
    (hset : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsMatchedCenterSetting V F Fb red D T Tb P τP R Rb)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra Λ K) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : K) (hpack : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltChartPresentationAtBoundary D T R C' L Lb A' σ' z δ f₀) (hS3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltGeneratorIsMonomial D Tb C' L δ)
    [hz : (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime]
    (ιK : Kb →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (hιK : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.IsCompatibleFractionFieldEmbedding D C' L z ιK)
    (σQ : S' →+* O) (hσt : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' σQ) (hu : ∀ m, m ∉ z → V.v (σQ m) = 1)
    (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (hQ : D.IsChartTiltOf V τQ (σQ.comp L.Φ)) :
    ∀ (x : Kb) (hx : x ∈ τQ.R), x ∈ Rb → ∀ s m : S', m ∉ z →
      ιK x * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m) =
        algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s) →
      τQ.η ⟨x, hx⟩ * algebraMap O (FractionRing O) (σQ m) = algebraMap O (FractionRing O) (σQ s) := by
  classical
  haveI : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  obtain ⟨hpk, -⟩ := id hpack
  obtain ⟨-, -, -, -, -, -, -, -, -, hpz, -, -, -, -, hδ0, -, -, -, -, -, ⟨hz', hreg, hrsp⟩⟩ := id hpk
  haveI : IsRegularLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := hreg
  haveI : IsIntegrallyClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have h0 : ∀ r : kb, ∃ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ιK (algebraMap kb Kb r) = algebraMap _ _ b := fun r => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.algkb r)
    exact ⟨_, hιK (algebraMap kb D.Rb r) s (by rw [D.ιkb]; exact hs.symm)⟩
  obtain ⟨fo, hTB, hfoT, hfo0, hTR, hR0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_eq_residueSubalgebra V hAC hF1 hkb hBk hVk hNk hCU F Fb red D T Tb P τP R Rb hset
    C' L Lb A' σ' z δ f₀ hpack hS3 hrsp ιK h0 hιK
  set ψ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z with hψ
  let θ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction V z hpz σQ hu
  have hθ : ∀ y, θ (ψ y) = σQ y := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction_mk V z hpz σQ hu
  have hCR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb := hset.2.2.2.2.2.1
  have hfoR : fo ∈ D.Rb := hTR fo hfoT
  obtain ⟨fo3, hT3, hfo3, so3, hso3, ⟨vv, -, hvv⟩, -⟩ := hS3
  have hsQp : ∀ y ∈ Ideal.span {(p : S')}, σQ y = 0 := fun y hy => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero]
  have hσso3 : σQ (L.Φ so3) ≠ 0 := by
    intro h0'
    have e := hsQp _ hvv
    rw [map_sub, map_mul, h0', zero_mul, zero_sub, neg_eq_zero] at e
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.monomial_ne_zero_of_isTiltPoint V C' σQ hσt δ hδ0 e
  have hdle := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK
  have hθ3 : θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hdle ⟨fo3, hT3 fo3 hfo3⟩)) ≠ 0 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localMap_residueChart D C' L ψ ιK h0 hιK _ so3 hso3, hθ]
    exact hσso3
  have hfoθ : θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hdle ⟨fo, hfoR⟩)) ≠ 0 := by
    intro h0'
    apply hθ3
    have hsplit : (Subalgebra.inclusion hdle ⟨fo3, hT3 fo3 hfo3⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0) =
        Subalgebra.inclusion hdle ⟨fo, hfoR⟩ * ⟨fo3 / fo, hTB fo3 hfo3⟩ := by
      apply Subtype.ext
      show fo3 = fo * (fo3 / fo)
      field_simp
    rw [hsplit, map_mul, map_mul, h0', zero_mul]
  intro x hx hxR s m hm he
  have hxS : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le_subring D C' L ψ ιK h0 hιK Tb fo hTB Rb hR0 hxR
  have hxR0 : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra D C' L ψ ιK h0 hιK Tb fo hTB := hR0 ▸ hxR
  have hxl := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra_le_localization D C' L ψ ιK h0 hιK θ Tb fo hTB hBk hCR hTR hfoR hfoθ hxR0
  obtain ⟨hxQ, hη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_eval_of_mem_localization V D C' L ψ ιK h0 hιK θ σQ hθ τQ hQ hxl hxS
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨x, hxS⟩ * ψ m = ψ s := by
    apply IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z))
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.algebraMap_integralSubalgebraHom]
    exact he
  have hθe := congrArg θ hB
  rw [map_mul, hθ, hθ] at hθe
  rw [show (⟨x, hx⟩ : τQ.R) = ⟨x, hxQ⟩ from rfl, hη, ← map_mul, hθe]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PartnerPointConstruction.ResidueCompatibility
