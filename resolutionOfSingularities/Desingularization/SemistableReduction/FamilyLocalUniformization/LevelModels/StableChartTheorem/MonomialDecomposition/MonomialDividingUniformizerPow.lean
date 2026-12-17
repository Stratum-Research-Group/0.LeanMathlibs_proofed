import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.MonomialDecomposition.LevelData
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

variable {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {Ω : Type u} [Field Ω] [Algebra g.Eb Ω] (w : Valuation Ω ℝ≥0)

theorem algebraMap_mem_subalgebra {K : Type u} [Field K] [Algebra g.Eb K] (R' : Subalgebra g.vE.integer K) {c : g.Eb} (hc : g.vE c ≤ 1) :
    algebraMap g.Eb K c ∈ R' :=
  R'.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem exists_pow_le_of_lt_one {a b : ℝ≥0} (ha : a < 1) (hb : b ≠ 0) : ∃ M : ℕ, a ^ M ≤ b := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hb) ha
  exact ⟨M, hM.le⟩

theorem monomialOfDvdUniformizerPow_of_isAlgClosed : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.MonomialOfDvdUniformizerPow g w := by
  intro K C D fs hfs ⟨h, hh, N, hN⟩
  have hπ0 : (algebraMap g.Eb Ω C.π) ≠ 0 := by simpa using C.pi_ne
  have hf0' : ((D.L.incl fs : K) : Ω) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hN
    exact pow_ne_zero N hπ0 hN.symm
  have hf0K : D.L.incl fs ≠ 0 := by
    intro h0
    exact hf0' (by rw [h0]; rfl)
  have hf0 : fs ≠ 0 := by
    rintro rfl
    exact hf0K (map_zero _)
  obtain ⟨ps, hps⟩ := D.L.base C.π D.piLev
  obtain ⟨M, hM⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.exists_pow_le_of_lt_one D.L.lt (b := g.vE (C.π ^ N)) (by simpa using pow_ne_zero N C.pi_ne)
  have hcE : D.L.ϖ ^ M / C.π ^ N ∈ D.L.E := div_mem (pow_mem D.L.mem M) (pow_mem D.piLev N)
  have hc1 : g.vE (D.L.ϖ ^ M / C.π ^ N) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hM zero_le
  obtain ⟨cs, hcs⟩ := D.L.base _ hcE
  have hcsR : cs ∈ D.L.comapSubalgebra D.R' := by
    change D.L.incl cs ∈ D.R'
    rw [hcs]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.algebraMap_mem_subalgebra g D.R' hc1
  have hhs : ((D.L.incl (ps ^ N / fs) : K) : Ω) = h := by
    rw [map_div₀, map_pow, hps]
    push_cast
    rw [div_eq_iff hf0', mul_comm h]
    exact hN.symm
  have hhsR : ps ^ N / fs ∈ D.L.comapSubalgebra D.R' := by
    change D.L.incl _ ∈ D.R'
    rw [D.same, hhs]
    exact hh
  have hpis : D.L.incl D.L.formUniformizer = algebraMap g.Eb K D.L.ϖ := (D.L.base D.L.ϖ D.L.mem).choose_spec
  have hps0 : ps ≠ 0 := by
    rintro rfl
    rw [map_zero] at hps
    exact C.pi_ne ((map_eq_zero _).1 hps.symm)
  have hkey : D.L.formUniformizer ^ M = (cs * (ps ^ N / fs)) * fs := by
    apply D.L.incl.injective
    have hπK : algebraMap g.Eb K C.π ≠ 0 := by simpa using C.pi_ne
    simp only [map_mul, map_pow, map_div₀, hpis, hcs, hps]
    field_simp
  have hpisR : D.L.formUniformizer ∈ D.L.comapSubalgebra D.R' := by
    change D.L.incl _ ∈ D.R'
    rw [hpis]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.algebraMap_mem_subalgebra g D.R' D.L.lt.le
  refine ⟨(D.same _).2 hfs, hf0, ?_⟩
  intro z hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨(D.L.comapSubalgebra D.R').mul_mem a.2 hpisR, M, ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨a ^ M * ⟨_, (D.L.comapSubalgebra D.R').mul_mem hcsR hhsR⟩, ?_⟩
  change ((a : D.L.formField) ^ M * (cs * (ps ^ N / fs))) * fs = ((a : D.L.formField) * D.L.formUniformizer) ^ M
  rw [mul_pow, hkey]
  ring

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels
