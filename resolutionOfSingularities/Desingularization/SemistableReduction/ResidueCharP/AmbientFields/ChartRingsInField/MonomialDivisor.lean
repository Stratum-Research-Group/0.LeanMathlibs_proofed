import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ChartRingsInField.ChartCoordinates
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ChartRingsInField.ChartModel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {Ω : Type u} [Field Ω] [Algebra g.Eb Ω] {w : Valuation Ω ℝ≥0}

theorem mem_monomials_chartRingInField_of_mul_eq_pi_pow (hw : w.comap (algebraMap g.Eb Ω) = g.vE) {K : IntermediateField g.Eb Ω} (C : ValuationChart w K) {f h : Ω} (hf : f ∈ C.R) (hh : h ∈ C.R)
    {N : ℕ} (hN : f * h = algebraMap g.Eb Ω C.π ^ N) : (⟨f, C.mem_field_of_mem_ring hf⟩ : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g K) (chartRingInField g w hw C) := by
  have hπ0 : (algebraMap g.Eb Ω C.π) ≠ 0 := by simpa using C.pi_ne
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hN
    exact pow_ne_zero N hπ0 hN.symm
  obtain ⟨M, hM⟩ := exists_pow_le_of_lt_one g.π_lt (b := g.vE (C.π ^ N)) (by simpa using pow_ne_zero N C.pi_ne)
  have hc1 : g.vE (g.π ^ M / C.π ^ N) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hM zero_le
  have hcR : algebraMap g.Eb K (g.π ^ M / C.π ^ N) ∈ chartRingInField g w hw C := algebraMap_mem_subalgebra_of_valuation_le_one g _ hc1
  have hπR : algebraMap g.Eb K g.π ∈ chartRingInField g w hw C := algebraMap_mem_subalgebra_of_valuation_le_one g _ g.π_lt.le
  have hhR : (⟨h, C.mem_field_of_mem_ring hh⟩ : K) ∈ chartRingInField g w hw C := hh
  have hkey : algebraMap g.Eb K g.π ^ M = (algebraMap g.Eb K (g.π ^ M / C.π ^ N) * (⟨h, C.mem_field_of_mem_ring hh⟩ : K)) * (⟨f, C.mem_field_of_mem_ring hf⟩ : K) := by
    apply Subtype.ext
    change algebraMap g.Eb Ω g.π ^ M = algebraMap g.Eb Ω (g.π ^ M / C.π ^ N) * h * f
    rw [mul_assoc, mul_comm h f, hN, map_div₀, map_pow, map_pow]
    field_simp
  refine ⟨hf, fun h0 => hf0 (congrArg Subtype.val h0), ?_⟩
  intro z hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨(chartRingInField g w hw C).mul_mem a.2 hπR, M, ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨a ^ M * ⟨_, (chartRingInField g w hw C).mul_mem hcR hhR⟩, ?_⟩
  change ((a : K) ^ M * (algebraMap g.Eb K (g.π ^ M / C.π ^ N) * (⟨h, C.mem_field_of_mem_ring hh⟩ : K))) * (⟨f, C.mem_field_of_mem_ring hf⟩ : K) = ((a : K) * algebraMap g.Eb K g.π) ^ M
  rw [mul_pow, hkey]
  ring

theorem divisorOfMonomialIsMonomial_of_monomialEqUnitMulTerm [IsAlgClosed Ω] (hw : w.comap (algebraMap g.Eb Ω) = g.vE) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hF : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite g.vE)
    (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm g.vE) : DivisorOfMonomialIsMonomial g.Eb Ω w := by
  have hgr : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap g.Eb Ω)) := hw ▸ g.ground
  intro K C f f' hf hf' hff
  obtain ⟨h, hh, N, hN⟩ := MonomialDivisors.exists_mul_eq_pi_pow_of_isMonomial_mul (Desingularization.SemistableReduction.LevelSubrings.LocalUniformization.monomialProperties hgr) hf' hff
  obtain ⟨q, -, hq0, hu⟩ := hM K (groundConstantIdealOnBase g K) (chartRingInField g w hw C) (chartRingInField_isPoint hw (Desingularization.SemistableReduction.LevelSubrings.LocalUniformization.standardEtaleForm_chartRingsNormal_dualDerivationsExist hgr).2.2.1 hB hF C) (logCoord C hw) ⟨f, C.mem_field_of_mem_ring hf⟩
    (mem_monomials_chartRingInField_of_mul_eq_pi_pow hw C hf hh hN)
  obtain ⟨huR, hw1⟩ := (isUnitIn_chartRingInField_iff hw C _).1 hu
  have hT : ((Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (logCoord C hw).e q : K) : Ω) = algebraMap g.Eb Ω q.1 * ∏ i, C.x i ^ q.2 i := coe_monomialTerm C q
  have hT0 : algebraMap g.Eb Ω q.1 * ∏ i, C.x i ^ q.2 i ≠ 0 :=
    mul_ne_zero (by simpa using hq0) (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.boundaryCoord_ne_zero i))
  have hfe : f = (((⟨f, C.mem_field_of_mem_ring hf⟩ : K) / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (logCoord C hw).e q : K) : Ω) * (algebraMap g.Eb Ω q.1 * ∏ i, C.x i ^ q.2 i) := by
    push_cast
    rw [hT, div_mul_cancel₀ _ hT0]
  rw [hfe]
  exact (C.isMonomial_of_valuation_eq_one huR hw1).mul ((C.isMonomial_algebraMap hq0).mul (ValuationChart.IsMonomial.prod _ fun i _ => (C.isMonomial_boundaryCoord i).zpow _))

end Desingularization.SemistableReduction.LevelIdeals.LogCoordinates
