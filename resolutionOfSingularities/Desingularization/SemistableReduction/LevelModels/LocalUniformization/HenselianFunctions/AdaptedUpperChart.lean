import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerWords
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EventuallyOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialPropertiesOfAdmissibleBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
namespace TowerData
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}

theorem exists_chart_hasMonomialDenominatorsOver_isAdaptedMonomial [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω))
    (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) (hE : HasMonomialLocalUniformization (normValuation Ω) K)
    (hF : IsFull (normValuation Ω) K) {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hA : IsAffineModel (normValuation Ω) K A) (S₁ : Finset Ω)
    (hS₁ : ∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) {m : ℝ≥0} (hm : m < 1) :
    ∃ C₁ : ValuationChart (normValuation Ω) K, C₁.HasMonomialDenominatorsOver A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧ m < C₁.expNegEps ^ 4 := by
  obtain ⟨C₀, hD, hS⟩ := hE A hA S₁ hS₁
  obtain ⟨m', hm1, hm2⟩ := exists_between hm
  set θ := NNReal.sqrt (NNReal.sqrt m') with hθ
  have hθ1 : θ < 1 := by
    rw [hθ, ← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt, ← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt]; exact hm2
  have hθ4 : θ ^ 4 = m' := by
    have : θ ^ 4 = (θ ^ 2) ^ 2 := by ring
    rw [this, hθ, NNReal.sq_sqrt, NNReal.sq_sqrt]
  obtain ⟨C₁, hle, hlt⟩ := ((Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.expNegEpsBoundedMonotoneTendsToOne_of_isGround hw hDiv) K hE C₀).2.2.2 hF θ hθ1
  refine ⟨C₁, hD.trans_isRefinedBy hle,
    fun ψ hψ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdaptedMonomials.isAdaptedMonomial_of_isRefinedBy hle (hS ψ hψ), ?_⟩
  calc m < m' := hm1
    _ = θ ^ 4 := hθ4.symm
    _ < C₁.expNegEps ^ 4 := pow_lt_pow_left₀ hlt zero_le (by norm_num)

theorem norm_symm_apply (Φ : ParameterFamily K a) (z : Ω) : ‖Φ.g.symm z‖ = ‖z‖ := by
  have := Φ.iso (Φ.g.symm z)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem map_mem_henselization_adjoinParams (hHenselizationIsImmediateField : HenselianValuations.HenselizationIsImmediateField k Ω (normValuation Ω)) (Φ : ParameterFamily K a) {f : Ω} (hf : f ∈ adjoinParams K a) :
    Φ.g f ∈ henselization (normValuation Ω) (adjoinParams K a) ∧ Φ.g.symm f ∈ henselization (normValuation Ω) (adjoinParams K a) := by
  have h0 : f ∈ henselization (normValuation Ω) (adjoinParams K a) := mem_henselization_of_mem hHenselizationIsImmediateField hf
  refine ⟨?_, ?_⟩
  · rw [← Φ.hens_eq]; exact ⟨f, h0, rfl⟩
  · rw [← Φ.hens_eq] at h0
    obtain ⟨y, hy, hyf⟩ := h0
    rw [← hyf, AlgEquiv.symm_apply_apply]; exact hy

theorem exists_upperChart_mem_localHenselization [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω))
    (hMemLocalHenselizationEventually : MemLocalHenselizationEventually k Ω) (hV : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) (hE : HasMonomialLocalUniformization (normValuation Ω) K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (C₀ C' : ValuationChart (normValuation Ω) K) :
    ∃ Ctop : ValuationChart (normValuation Ω) K, C'.IsRefinedBy Ctop ∧
      (∀ t, ∀ f ∈ C₀.R, (FF t).g f ∈ localHenselization (normValuation Ω) (productChartRing Ctop a) ∧ (FF t).g.symm f ∈ localHenselization (normValuation Ω) (productChartRing Ctop a)) ∧
      ∀ t l jj i, (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ localHenselization (normValuation Ω) (productChartRing Ctop a) := by
  classical
  have hO := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.localUniformizationOneRingDirected hw
  have hHenselizationIsImmediateField := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.isAdmissibleBase hw)
  have hL : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω) := chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartRingsNormal hw)
  have hP1 : ExistsProductChart k Ω := existsProductChart hw
  have hKa : ∀ f ∈ K, f ∈ adjoinParams K a := fun f hf => (le_sup_left : K ≤ adjoinParams K a) hf
  have hz : ∀ t l jj (i : Fin (TH.D + 1)), (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ henselization (normValuation Ω) (adjoinParams K a) ∧
      ‖(FF t).g.symm ((TH.ψ t l jj).coeff i)‖ ≤ 1 := fun t l jj i =>
    ⟨(map_mem_henselization_adjoinParams hHenselizationIsImmediateField (FF t) (TH.ψ_mem t l jj i).1).2, by rw [norm_symm_apply]; exact (TH.ψ_mem t l jj i).2⟩
  obtain ⟨C₂, hC₂⟩ := eventuallyOnCharts_and hO hE (eventuallyOnCharts_isRefinedBy C') (eventuallyOnCharts_and hO hE
    (eventuallyOnCharts_forall_fintype hO hE C' fun t => eventuallyOnCharts_and hO hE
      (eventuallyOnCharts_map_mem_localHenselization hMemLocalHenselizationEventually hL hP1 hO hV hE hG (FF t).g (FF t).iso (fun f hf => (map_mem_henselization_adjoinParams hHenselizationIsImmediateField (FF t) (hKa f hf)).1) C₀)
      (eventuallyOnCharts_map_mem_localHenselization hMemLocalHenselizationEventually hL hP1 hO hV hE hG (FF t).g.symm (norm_symm_apply (FF t))
        (fun f hf => (map_mem_henselization_adjoinParams hHenselizationIsImmediateField (FF t) (hKa f hf)).2) C₀))
    (eventuallyOnCharts_forall_fintype hO hE C' fun t => eventuallyOnCharts_forall_fintype hO hE C' fun l => eventuallyOnCharts_forall_fintype hO hE C' fun jj =>
      eventuallyOnCharts_forall_fintype hO hE C' fun i : Fin (TH.D + 1) => eventuallyOnCharts_mem_localHenselization hMemLocalHenselizationEventually hV hE C' hG (hz t l jj i).1 (hz t l jj i).2))
  obtain ⟨h1, h2, h3⟩ := hC₂ C₂ (ValuationChart.IsRefinedBy.refl C₂)
  refine ⟨C₂, h1, fun t f hf => ⟨(h2 t).1 f hf, (h2 t).2 f hf⟩, fun t l jj i => ?_⟩
  by_cases hi : i ≤ TH.D
  · exact h3 t l jj ⟨i, Nat.lt_succ_of_le hi⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((TH.ψ_deg t l jj).trans_lt (not_le.1 hi)), map_zero]
    exact HenselizationSubalgebra.mem_localHenselization (Subalgebra.zero_mem _)

end TowerData
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
