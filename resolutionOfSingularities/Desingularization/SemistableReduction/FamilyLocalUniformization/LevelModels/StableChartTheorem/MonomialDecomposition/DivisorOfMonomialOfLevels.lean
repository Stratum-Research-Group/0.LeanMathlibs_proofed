import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.MonomialDecomposition.ChartSubalgebraLocalization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.MonomialDecomposition.LogCoordinatesOfChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.MonomialDecomposition.MonomialFactorization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {Ω : Type u} [Field Ω] [Algebra g.Eb Ω] {w : Valuation Ω ℝ≥0}

theorem exists_levelData_isPoint [IsAlgClosed Ω] [IsAlgClosed kk] (hw : w.comap (algebraMap g.Eb Ω) = g.vE) (K : IntermediateField g.Eb Ω)
    (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart w K) (f : K) : ∃ D : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.LevelData g w C, f ∈ Set.range D.L.incl ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (D.L.comapSubalgebra D.R') := by
  classical
  have hgr : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap g.Eb Ω)) := hw ▸ g.ground
  obtain ⟨B, q, hfg, hF, hq, hEq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.exists_fg_chartSubalgebra_eq_localizationAt hw C
  obtain ⟨L₀, h0⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.forAllLargeForms_isChartDefinedOver_of_fg B hfg hF
  obtain ⟨L₁, h01, hπ⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g K).2.2 L₀ C.π
  obtain ⟨L, h1, hs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected L₁ (insert f (Finset.univ.image (fun i => ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.logCoordOfChart C hw).e i : K)) ∪
    (Finset.univ.image (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.logCoordOfChart C hw).y ∪ Finset.univ.image (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.logCoordOfChart C hw).W)))
  have hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L B := h0 L (h01.trans h1)
  have hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.chartSubalgebra g w hw C) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.isVertical_chartSubalgebra hw C
  have hπL : C.π ∈ L.E := h1.1 hπ
  have hpt : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.chartSubalgebra g w hw C) := by
    rw [hEq]
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.seriesIsOfLevel_refinement kk g K L B q hq hch (hEq ▸ hV)).1
  have hIs : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L.comapSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.chartSubalgebra g w hw C)) := by
    rw [hEq]
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.isPoint_comapSubalgebra_localizationAt L B hfg hF hch q hq ?_
    rw [← hEq]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.mem_chartSubalgebra_of_isIntegral hw (Desingularization.SemistableReduction.LevelSubrings.LocalUniformization.standardEtaleForm_chartRingsNormal_dualDerivationsExist hgr).2.2.1 C
  refine ⟨{ L := L, R' := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.chartSubalgebra g w hw C, Cg := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.logCoordOfChart C hw, same := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.mem_chartSubalgebra_iff hw C, funF := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.isFunctionField_of_fg_of_fractionFieldEq B hfg hF, vert := hV, pt := hpt
            eLev := fun i => ?_, yLev := fun i => ?_, WLev := fun i => ?_, tLev := fun s i => ?_, eX := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.logCoordOfChart_monomialBase C hw, piLev := hπL }, ?_, hIs⟩
  · exact hs _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  · exact hs _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  · exact hs _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  · rcases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.logCoordOfChart_vertices_eq_one_or_eq_pi C hw s i with h | h
    · rw [h]; exact one_mem _
    · rw [h]; exact hπL
  · exact hs _ (Finset.mem_insert_self _ _)

theorem divisorOfMonomialIsMonomial_of_charP [IsAlgClosed Ω] [IsAlgClosed kk] (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hw : w.comap (algebraMap g.Eb Ω) = g.vE) : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial g.Eb Ω w := by
  have hgr : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap g.Eb Ω)) := hw ▸ g.ground
  intro K C f f' hf hf' hff
  obtain ⟨h, hh, N, hN⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDivisors.exists_mul_eq_pi_pow_of_isMonomial_mul (Desingularization.SemistableReduction.LevelSubrings.LocalUniformization.monomialProperties hgr) hf' hff
  obtain ⟨D, ⟨fs, hfs⟩, hIs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.exists_levelData_isPoint hw K C ⟨f, C.mem_field_of_mem_ring hf⟩
  have hfs' : ((D.L.incl fs : K) : Ω) = f := by rw [hfs]
  have hm := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.monomialOfDvdUniformizerPow_of_isAlgClosed g w K C D fs (hfs' ▸ hf) ⟨h, hh, N, by rw [hfs']; exact hN⟩
  obtain ⟨u, hu, a, n, he⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.monomial_eq_unit_mul_prod_zpow_of_isPoint g p K D.L D.R' D.Cg D.funF D.vert D.pt D.eLev D.yLev D.WLev D.tLev hIs fs hm
  have hu0 : ((D.L.incl u : K) : Ω) ≠ 0 := by
    simpa using hu.2.1
  have huR : ((D.L.incl u : K) : Ω) ∈ C.R := (D.same _).1 hu.1
  have huR' : ((D.L.incl u : K) : Ω)⁻¹ ∈ C.R := by
    have h3 := (D.same _).1 hu.2.2
    simpa using h3
  have hw1 : w ((D.L.incl u : K) : Ω) = 1 := by
    have hp : w ((D.L.incl u : K) : Ω) * w ((D.L.incl u : K) : Ω)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
    refine le_antisymm (C.valuation_le_one huR) ?_
    calc (1 : ℝ≥0) = _ := hp.symm
      _ ≤ w ((D.L.incl u : K) : Ω) * 1 := mul_le_mul_of_nonneg_left (C.valuation_le_one huR') zero_le
      _ = _ := mul_one _
  have hmono : C.IsMonomial (∏ i, ((D.Cg.e i : K) : Ω) ^ a i) :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart.IsMonomial.prod _ fun i _ => by
      obtain ⟨j, hj⟩ := D.eX i
      rw [hj]
      exact (C.isMonomial_boundaryCoord j).zpow _
  have hc : C.IsMonomial (algebraMap g.Eb Ω D.L.ϖ ^ n) := (C.isMonomial_algebraMap D.L.ne).zpow n
  have hfe : f = ((D.L.incl u : K) : Ω) * (∏ i, ((D.Cg.e i : K) : Ω) ^ a i) * algebraMap g.Eb Ω D.L.ϖ ^ n := by
    rw [← hfs', he]
    push_cast
    rfl
  rw [hfe]
  exact ((C.isMonomial_of_valuation_eq_one huR hw1).mul hmono).mul hc

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels
