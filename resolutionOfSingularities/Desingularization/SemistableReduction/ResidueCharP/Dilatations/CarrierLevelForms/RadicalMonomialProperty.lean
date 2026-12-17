import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueCharts
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem radicalMonomialProperty_of_pointProperty (hO : ExistsResidueMapAndCenter g) : RadiusIsMonomial g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ h hρ R' R hb m hm i hle t ht
  obtain ⟨ρo, -, hpt⟩ := hO A L 𝔰 G Y ξ φ K' ρ h hρ
  obtain ⟨R₀, hR₀X, -, -, hdn, hsp⟩ := hpt R' R hb
  have hspec := hsp m hm i hle
  obtain ⟨-, hT0, hrad⟩ := A.c.rad m hm i R₀ hspec
  have hϖπ : algebraMap g.Eb A.K A.F.ϖ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀ := by
    refine Submodule.subset_span ⟨R₀, hR₀X, ⟨le_rfl, fun _ e => e⟩, ?_⟩
    rw [A.F.const R₀ hR₀X]
    exact Submodule.subset_span rfl
  obtain ⟨-, n, hn⟩ := hrad hϖπ
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
  have hrT : (r : A.K) * (m.p i).T = (algebraMap g.Eb A.K A.F.ϖ) ^ n := by
    rw [← hr, Subalgebra.smul_def]; rfl
  have hϖ0 : A.F.ϖ ≠ 0 := by
    intro h0
    have h1 := A.F.nrm
    rw [h0, map_zero, NNReal.coe_zero] at h1
    exact (Real.exp_pos (-1)).ne' h1.symm
  have hvϖ : 0 < g.vE A.F.ϖ ^ n :=
    pow_pos (by rw [pos_iff_ne_zero]; exact (map_ne_zero g.vE).2 hϖ0) n
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hvϖ L.lt
  let c : g.Eb := L.ϖ ^ N / A.F.ϖ ^ n
  have hc : g.vE c ≤ 1 := by
    show g.vE (L.ϖ ^ N / A.F.ϖ ^ n) ≤ 1
    rw [map_div₀, map_pow, map_pow, div_le_one hvϖ]
    exact hN.le
  have hpiN : L.incl (L.uniformizerForm ^ N) = algebraMap g.Eb A.K (L.ϖ ^ N) := by
    rw [map_pow, map_pow]
    congr 1
    exact L.compat L.subfieldUniformizer
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at ht
    exact hT0 ht.symm
  have hq : L.incl (L.uniformizerForm ^ N / t) ∈ R₀ := by
    have e : L.incl (L.uniformizerForm ^ N / t) = algebraMap g.Eb A.K c * r := by
      have hT : (m.p i).T ≠ 0 := hT0
      have hr' : (r : A.K) = (algebraMap g.Eb A.K A.F.ϖ) ^ n / (m.p i).T := by
        rw [eq_div_iff hT, hrT]
      rw [map_div₀, hpiN, ht, hr']
      simp only [c, map_div₀, map_pow]
      have hϖ' : algebraMap g.Eb A.K A.F.ϖ ≠ 0 := by simpa using hϖ0
      field_simp
    rw [e]
    exact R₀.mul_mem (R₀.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)) r.2
  have hqR : L.uniformizerForm ^ N / t ∈ R := hdn hq
  have hTA : L.incl t ∈ m.A i := by rw [ht]; exact (m.chart i).2.2.1.1
  have htR : t ∈ R := hle hTA
  refine ⟨htR, ht0, fun z hz => ?_⟩
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hpisR : L.uniformizerForm ∈ R := R.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)
  refine ⟨?_, N, ?_⟩
  · rw [Subalgebra.smul_def]; exact R.mul_mem s.2 hpisR
  · refine Submodule.mem_span_singleton.2 ⟨s ^ N * ⟨_, hqR⟩, ?_⟩
    simp only [Subalgebra.smul_def, MulMemClass.coe_mul, SubmonoidClass.coe_pow, mul_pow,
      smul_eq_mul]
    rw [mul_assoc, div_mul_cancel₀ _ ht0]

end Desingularization.SemistableReduction.LevelIdeals
