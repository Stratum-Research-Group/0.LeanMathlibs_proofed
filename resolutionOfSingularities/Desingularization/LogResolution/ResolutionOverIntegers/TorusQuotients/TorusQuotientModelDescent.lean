import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SnocGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'}
  {F' : EquivariantBoundaryVariety k K' (j + 1)} {Wp Vp : PointSpace k K'}

theorem torusQuotient_isCoveredByHomogeneousCharts (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k) (hQuotientOfHomogChartIsChart : QuotientOfHomogeneousChartIsChart k)
    (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp) {Jp : IdealSheaf k K'} (hJp : F'.IsAdmissibleIdeal F'.X Jp)
    (hSp : F'.G.IsCoveredByHomogeneousCharts (normalizedBlowup Vp (weightIdealProduct F'.G r))) : F.G.IsCoveredByHomogeneousCharts (torusQuotient (K := K) (normalizedBlowup Vp (weightIdealProduct F'.G r))) := by
  have hTO := H.2.2.2.2.2.2.1
  have hTorsorDescent : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorDescentHypotheses F W V' Nn Dd r T F' Jp :=
    ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, hTO, hJp⟩
  rintro S ⟨R', hR', rfl⟩
  obtain ⟨-, R₀, hR₀, hd⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup hB H hR'
  obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, -, hu, -, -⟩ := exists_radiusTorsorChart_isUnitIn hTO hR₀
  obtain ⟨m, hm, hml⟩ := exists_mem_piece_of_isRadiusTorsorChartData hTO hRadiusTorsorChartData
  have huR' : IsUnitIn R' (algebraMap K K' (m₂ / m₁) * T ^ r) := ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  obtain ⟨B, hBc, hBi, hRB, hBsub⟩ := hSp R' hR'
  obtain ⟨B2, hB2c, hB2i, hRB2, hB2B, hB2u⟩ := TorsorBlowupDescent.exists_isHomogeneous_chart_isUnitIn hB hG hBc hBi hRB hm huR'
  have hpos : 0 < m (Fin.last j) := by rw [hml]; exact_mod_cast H.2.2.2.2.1
  obtain ⟨hc, heq⟩ := hQuotientOfHomogChartIsChart K K' j F W V' Nn Dd r T F' Jp hTorsorDescent B2 _ m hB2c hB2i hB2u hm hpos
  refine ⟨comapBase B2, hc, isHomogeneous_comapBase hG F.G F'.G hTO.2.2.2.2.2.1
    (torsorWeightZeroMemRange k K K' j F W V' Nn Dd r T F' Jp hTorsorDescent) hB2i, ?_, ?_⟩
  · rw [← heq]; exact ⟨R', hRB2, rfl⟩
  · rw [← heq]; exact fun _ ⟨x, hx, e⟩ => ⟨x, hBsub (hB2B hx), e⟩

theorem principal_and_exists_isBlowupModel_torusQuotient (hD1 : ModelsDescendToTorusQuotient k) (hQuotientOfHomogChartIsChart : QuotientOfHomogeneousChartIsChart k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k)
    (hI : IdealSheafProperties k) (hM : ModelProperties k) (hNb : NormalizedBlowupProperties k) (hN : NormalizedBlowupIsVariety k) (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp)
    (hsnc : ∀ R ∈ Vp, IsStrictNormalCrossingsPrincipal (pullback F'.X F'.π) R) :
    (∀ R ∈ normalizedBlowup Vp (weightIdealProduct F'.G r), ∃ g, pullback F'.X F'.π R = spanIn R {g}) ∧
    (∀ R ∈ torusQuotient (K := K) (normalizedBlowup Vp (weightIdealProduct F'.G r)), ∃ g, pullback F.X F.π R = spanIn R {g}) ∧
    F.G.IsCoveredByHomogeneousCharts (torusQuotient (K := K) (normalizedBlowup Vp (weightIdealProduct F'.G r))) ∧
    ∃ W', F.IsBlowupModel W' ∧ IsOpenSubspace (torusQuotient (K := K) (normalizedBlowup Vp (weightIdealProduct F'.G r))) W' := by
  have hQ := weightIdealProduct_isAdmissibleIdeal hB hV hG hI hM H
  obtain ⟨-, -, -, hSi⟩ := normalizedBlowup_isNormalVariety_isCoveredByHomogeneousCharts hB hV hG hI hM hN H
  have hPush := RegularLogBlowup.blowupOfInvariantOpenIsOpenInModel_of_modelProperties k hM hNb
  have hup := exists_pullback_boundaryIdeal_eq_spanIn_singleton hB hI H hsnc
  have hV'v := isNormalVariety_of_torsorDescentHypotheses hV hM H
  have H' := H
  obtain ⟨hW, hV'o, hV'ne, hV'inv, hr, hTH, hTO, ⟨J, hJ, hWpe⟩, hVp, hne, hinv⟩ := H
  rw [hWpe] at hVp
  obtain ⟨I', hI', hOpen1⟩ := hPush K' (j + 1) F' J Vp (weightIdealProduct F'.G r) hJ hVp hne hinv hQ
  obtain ⟨-, ⟨Jbar, hJbar, hq, -⟩, hquot, hprin⟩ :=
    hD1 K K' j F W V' Nn Dd r T F' I' hW hV'o hV'ne hV'inv hr hTH hTO hI'
  refine ⟨hup, ?_, torusQuotient_isCoveredByHomogeneousCharts hB hG hQuotientOfHomogChartIsChart H' hI' hSi, ?_⟩
  · have hIW : IsCoherentIdeal W (pullback F.X F.π) := (hM.var hW).2.2.2.1.1
    have hIV' : IsCoherentIdeal V' (pullback F.X F.π) := fun A hA hAV => hIW A hA (hAV.trans hV'o.1)
    have hpr := hprin (normalizedBlowup Vp (weightIdealProduct F'.G r)) (pullback F.X F.π) hOpen1 hSi hIV' (fun R' hR' => by
      obtain ⟨hl, R₀, hR₀, hd⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup hB H' hR'
      show ∃ g, _ = _; rw [pullToExtension_pullback_eq_pullback_boundaryIdeal hB hV hM H' hl hR₀ hd]; exact hup R' hR')
    intro R hR
    obtain ⟨R', hR', rfl⟩ := hR
    obtain ⟨hl, R₀, hR₀, hd⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup hB H' hR'
    have hOv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V' F.X := fun R₁ hR₁ => (hM.var hW).2.2.1.1 R₁ (hV'o.1 hR₁)
    rw [← hI.pull_pull F.var hV'v hOv (CubeExtension.isLocalSubalgebra_comapBase hl) (exists_mem_dominates_comapBase_of_dominates hB H' hR₀ hd)]
    exact hpr _ ⟨R', hR', rfl⟩
  · have h2 := (hquot _ hOpen1 hSi).1
    rw [hq] at h2
    obtain ⟨J0, hJ0, rfl⟩ := hW
    obtain ⟨I'', hI'', h3⟩ := hPush K j F J0 V' Jbar hJ0 hV'o hV'ne hV'inv hJbar
    exact ⟨normalizedBlowup F.X I'', ⟨I'', hI'', rfl⟩, ⟨h2.1.trans h3.1, h2.2⟩⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent
