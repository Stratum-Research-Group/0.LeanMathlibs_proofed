import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterTransferToUntiltOfTubes
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.LocalizedReduction
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueSubalgebraInLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.TiltPointLinearity
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointAtPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartSection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTiltSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueChartEqSubalgebra
set_option synthInstance.maxHeartbeats 400000
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_eq_residueSubalgebra (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) {Λ K kb Kb : Type u} [CommRing Λ] [Field K]
    [Algebra Λ K] [FaithfulSMul Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a)
    (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hNk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) (hCU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimes V Λ kb)
    {jj : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R : Subalgebra Λ K) (Rb : Subalgebra kb Kb)
    (hset : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsMatchedCenterSetting V F Fb red D T Tb P τP R Rb)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra Λ K) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : K) (hpack : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltChartPresentationAtBoundary D T R C' L Lb A' σ' z δ f₀) (hS3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltGeneratorIsMonomial D Tb C' L δ)
    [hz : (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime]
    [IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))))] [IsIntegrallyClosed (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))))]
    (hrsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => algebraMap _ (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})))) (Ideal.Quotient.mk (Ideal.span {(p : S')})
        (C'.coord (C'.xs.orderEmbOfFin rfl i)))))
    (ιK : Kb →+* FractionRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})))))
    (h0 : ∀ r : kb, ∃ b : Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))), ιK (algebraMap kb Kb r) = algebraMap _ _ b)
    (hιK : ∀ (x : D.Rb) (s : D.S), D.ιb x = Ideal.Quotient.mk _ s →
      ιK x = algebraMap _ (FractionRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (L.Φ s))) :
    ∃ (fo : Kb) (hTB : ∀ f ∈ Tb, f / fo ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0), fo ∈ Tb ∧ fo ≠ 0 ∧ (∀ f ∈ Tb, f ∈ D.Rb) ∧
      Rb = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra D C' L (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z) ιK h0 hιK Tb fo hTB := by
  classical
  set ψ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z with hψdef
  obtain ⟨hpk, hxα⟩ := hpack
  obtain ⟨-, -, -, -, -, -, -, -, hzp, hpz, -, -, -, -, hδ, -, -, -, -, -, -⟩ := id hpk
  haveI := hzp
  obtain ⟨hψp, -, -, hmax, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isLocalizedQuotientHom_localizedQuotient (p : S') z hpz
  have hxs : ∀ i ∈ C'.xs, ψ (C'.coord i) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.coord_ne_zero_of_regularParameters C' ψ hrsp
  obtain ⟨fo, hT, hfo, so, hso, ⟨vv, -, hvv⟩, hc⟩ := hS3
  have hspan0 : ∀ y, y ∈ Ideal.span {(p : S')} → ψ y = 0 := fun y hy => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [map_mul, hψp, mul_zero]
  have hψx : ψ (∏ l, C'.coord l ^ δ l) ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
    by_cases hl : l ∈ C'.xs
    · rw [map_pow]; exact pow_ne_zero _ (hxs l hl)
    · rw [hδ l hl, pow_zero, map_one]; exact one_ne_zero
  have hso2 : ψ (L.Φ so) * ψ vv = ψ (∏ l, C'.coord l ^ δ l) := by
    have := hspan0 _ hvv
    rw [map_sub, map_mul, sub_eq_zero] at this
    exact this
  have hψso : ψ (L.Φ so) ≠ 0 := fun h => hψx (by rw [← hso2, h, zero_mul])
  have hfoR : fo ∈ D.Rb := hT fo hfo
  have hιfo : ιK fo = algebraMap _ _ (ψ (L.Φ so)) := hιK ⟨fo, hfoR⟩ so hso
  have hιfo0 : ιK fo ≠ 0 := by
    rw [hιfo]; exact (map_ne_zero_iff _ (IsFractionRing.injective (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})))) _)).2 hψso
  have hfo0 : fo ≠ 0 := fun h => hιfo0 (by rw [h, map_zero])
  have hTB : ∀ f ∈ Tb, f / fo ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 := by
    intro f hf
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, hT f hf⟩)
    obtain ⟨c, hcc⟩ := hc f hf s hs.symm
    have e := hspan0 _ hcc
    rw [map_sub, map_mul, sub_eq_zero] at e
    refine ⟨ψ c, ?_⟩
    rw [map_div₀, div_eq_iff hιfo0, hιK ⟨f, hT f hf⟩ s hs.symm, hιfo, ← map_mul, e, mul_comm]
  refine ⟨fo, hTB, hfo, hfo0, hT, ?_⟩
  have hq0 : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hle : RingHom.ker ψ ≤ z := fun y hy => (hmax y).1 (by rw [RingHom.mem_ker.1 hy]; exact zero_mem _)
  obtain ⟨τ₂, ht₂, -, hn₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_tilt_point_at_prime V hAC hF1 D.n S' C' z (RingHom.ker ψ) hzp hq0 hle
    (RingHom.mem_ker.2 hψp) hxα (fun i hi h => hxs i hi (RingHom.mem_ker.1 h))
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  have hu₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_eq_one_of_not_mem V z τ₂ hn₂
  have hθ : ∀ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction V z hpz τ₂ hu₂ (ψ y) = τ₂ y := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction_mk V z hpz τ₂ hu₂
  obtain ⟨τQ, hQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsTiltPointOfChartTilt V Λ K kb Kb D (τ₂.comp L.Φ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.base_compatible hkb D _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.isTiltPoint_comp V D.C C' L τ₂ ht₂)
  have hfoθ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction V z hpz τ₂ hu₂
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK) ⟨fo, hfoR⟩)) ≠ 0 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localMap_residueChart D C' L ψ ιK h0 hιK ⟨fo, hfoR⟩ so hso, hθ]
    intro h
    have e := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction V z hpz τ₂ hu₂) hso2
    rw [map_mul, hθ, hθ, hθ, h, zero_mul] at e
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.monomial_ne_zero_of_isTiltPoint V C' τ₂ ht₂ δ hδ e.symm
  obtain ⟨hιbij, hιbbij, hfin, hCR, hRX, hCRb, hRbX, hred, hRC, hπ, hπb, hMP, hCUr, hRW, hRbW⟩ := hset
  have hR0W : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra D C' L ψ ιK h0 hιK Tb fo hTB ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb)) := by
    have hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsGeneratedOn D.Rb (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb)) (Tb : Set Kb) := ⟨fun f hf => hT f hf, fun _ _ => rfl⟩
    exact ((hNk.charts (hVk.spec_var hCRb) subset_rfl hG).2
      ⟨fo, hfo, hfo0, ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.centerIdeal D C' L ψ ιK h0 hιK Tb fo hTB, inferInstance, rfl⟩⟩).1
  have hval : ∀ x (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra D C' L ψ ιK h0 hιK Tb fo hTB), x ∈ τQ.R ∧
      τQ.seminorm x = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction V z hpz τ₂ hu₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra_le D C' L ψ ιK h0 hιK Tb fo hTB hx⟩)) := fun x hx =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_valuation_of_mem_residueSubalgebra V D C' L ψ ιK h0 hιK (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localizedReduction V z hpz τ₂ hu₂) Tb fo hTB τ₂ hθ hBk hCRb hT hfoR hfoθ τQ hQ hx
  obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.exists_liesOver_of_isLinearOverBase V τQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_isLinearOverBase V hkb τQ)
  have hcen : w.IsCentredAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra D C' L ψ ιK h0 hιK Tb fo hTB) := by
    refine ⟨fun x hx => by rw [hw.1]; exact (hval x hx).1, fun f hf => ?_⟩
    rw [hw.2, (hval f hf).2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.isUnitIn_residueSubalgebra_iff D C' L ψ ιK h0 hιK Tb fo hTB hf]
    refine ⟨by exact_mod_cast V.le_one _, ?_⟩
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.valuation_localizedReduction_lt_one_iff V z hpz τ₂ hu₂ hn₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨f, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra_le D C' L ψ ιK h0 hιK Tb fo hTB hf⟩)
    rw [mem_maximalIdeal, mem_nonunits_iff] at e
    exact_mod_cast e
  have hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb))) τQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra D C' L ψ ιK h0 hιK Tb fo hTB) :=
    ⟨hR0W, w, hw, hcen⟩
  have hQ' : D.IsChartTiltOf V τQ (τ₂.comp Lb.Φ) := by rw [← hpk.1]; exact hQ
  have key := (hCU hAC K Kb jj F Fb red D T Tb hιbij hιbbij hfin hCR hRX hCRb hRbX hred hRC hπ hπb hMP P τP R Rb
    hCUr hRW hRbW S' C' L Lb A' σ' z δ f₀ hpk z τ₂ τQ _ hzp hpz hxα ht₂ hn₂ hQ' hTC).1
  exact (key.2 rfl).symm

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueChartEqSubalgebra
