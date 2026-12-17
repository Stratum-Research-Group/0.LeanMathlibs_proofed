import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.CloseCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.CoordinateNorms
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.SameCenterMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.SectionEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.UltrametricNorms
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondenceExistence.CoordinateCorrespondenceExistence
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPointCenter.UntiltPointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondenceExistence.PartnerLink
section
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondenceExistence.coordinateCorrespondence_of_partnerLink (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hPL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondenceExistence.CoordinatesCloseIffValuesClose V Λ kb := by
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH _ ιK hιK x0 hx0 hw
    Q τQ hCQ hsg hτQc hres l
  have hH0 := hH
  obtain ⟨-, -, hTR, -, hS1, -, -⟩ := hH
  obtain ⟨hιbij, -, -, -, -, -, -, -, -, -, -, -, hCP, hUP, hTP⟩ := hTR
  obtain ⟨⟨hPack, -⟩, -, -, -, hμ, -, hnorm⟩ := hS1
  obtain ⟨-, -, -, -, hσs, hker, hΦ, -, -, -, hFFz, -, hnon, -, hδ, -, hsp, hform, -, ⟨hAR, -, -⟩, -⟩ := hPack
  have hkz : ∀ s, σ' s = 0 → s ∈ z := by
    intro s hs
    have : s ∈ Ideal.span {C'.equation p} := by rw [← hker]; exact hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 this
    exact z.mul_mem_right c hFFz
  obtain ⟨wQ, hwQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsSeminormPointUnder Λ K p O V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) Q
  have hUQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (T : Set K))) Q R :=
    ⟨hUP.1, wQ, hwQ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPointCenter.center_of_untilt_center V hwQ hsg.2.1⟩
  obtain ⟨jQ, τ₀Q, sQ, σQ, τq, hjQ, hdQ, hLQ, hcQ, -, -, hscQ, hdbQ, hιQ⟩ :=
    hPL K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH0 ιK hιK Q τQ R hCQ hUQ le_rfl
  obtain ⟨jP, τ₀P, sP, σP, τp, hjP, hdP, hLP, hcP, -, -, hscP, hdbP, hιP⟩ :=
    hPL K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH0 ιK hιK P τP R hCP hUP le_rfl
  have hlP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval_eq_liftEval V D C' L T A' σ' δ f₀ hιbij.2 hσs hker hΦ hδ hsp hform P (hAR.trans hsg.1.1) jP τ₀P hjP hLP
  have hlQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.sectionEval_eq_liftEval V D C' L T A' σ' δ f₀ hιbij.2 hσs hker hΦ hδ hsp hform Q (hAR.trans hsg.2.1.1) jQ τ₀Q hjQ hLQ
  have hspP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.span_lift_equation_eq_span V D L hLP
  have hspQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.span_lift_equation_eq_span V D L hLQ
  have hzP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.mem_iff_untiltNorm_lt_one_of_center V P R A' hAR hsg.1 σ' z jP hlP hnon hkz
  have hzQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.mem_iff_untiltNorm_lt_one_of_center V Q R A' hAR hsg.2.1 σ' z jQ hlQ hnon hkz
  have hsP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.mem_iff_val_lt_one_of_sameCenter V P z hzP hspP hcP hdP hscP
  have hsQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.mem_iff_val_lt_one_of_sameCenter V Q z hzQ hspQ hcQ hdQ hscQ
  have hres' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.val_sub_lt_one_of_sameGeometricCenter V P Q R A' hAR hsg σ' hlP hlQ hspQ hcP hcQ hdP hdQ hscP hscQ
  have hil : C'.xs.orderEmbOfFin rfl l ∈ C'.xs := Finset.orderEmbOfFin_mem C'.xs rfl l
  obtain ⟨w, hwu, hιx⟩ := hw l
  have hPR : Rb ≤ τP.R := by obtain ⟨-, wb, hov, hcen⟩ := hTP; rw [← hov.1]; exact hcen.1
  have hQR : Rb ≤ τQ.R := by obtain ⟨wb, hov, hcen⟩ := hτQc; rw [← hov.1]; exact hcen.1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.coordinate_close_iff_tilt V τP τQ Rb z ιK (x0 l) (hx0 l) hPR hQR _ w hwu hιx σP σQ hιP hιQ hsP hsQ hres']
  have hcloseP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltFieldNorm_coord_sub_lt V P A' (hAR.trans hsg.1.1) σ' hlP hspP hcP hil
  have hcloseQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.untiltFieldNorm_coord_sub_lt V Q A' (hAR.trans hsg.2.1.1) σ' hlQ hspQ hcQ hil
  have hbP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.val_coord_sub_lt_of_tiltChartDist V hcP hdP Del μ hμ (hnorm C' (Or.inl rfl) jP τ₀P hjP hdP) hdbP hil
  have hbQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.val_coord_sub_lt_of_tiltChartDist V hcQ hdQ Del μ hμ (hnorm C' (Or.inl rfl) jQ τ₀Q hjQ hdQ) hdbQ hil
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.norm_sub_lt_iff_of_close V.v (fun x y => V.v.map_add x y) (fun x => V.v.map_neg x) hbP hbQ
  rw [← hN, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.exists_common_close_iff V.v (fun x y => V.v.map_add x y) (fun x => V.v.map_neg x) (map_zero _)
    (sP (C'.coord (C'.xs.orderEmbOfFin rfl l))) (sQ (C'.coord (C'.xs.orderEmbOfFin rfl l)))]
  exact exists_congr fun b => and_congr (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.isCloseToTeichmuller_iff V P _ hcloseP b) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondence.isCloseToTeichmuller_iff V Q _ hcloseQ b)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondenceExistence.PartnerLink
