import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartHahnComponents
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.MonomialDecomposition.DivisorOfMonomialOfLevels
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GaussVariableExtension
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.InductionOnCorank
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem isAlgClosed_of_valuedGround {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : IsAlgClosed kk := by
  have : IsAlgClosed g.Eb := g.ground.1
  refine IsAlgClosed.of_exists_root kk fun f hm hirr => ?_
  have hdeg : (f.map (algebraMap kk g.Eb)).degree ≠ 0 := by
    rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  have hx' : f.eval₂ (algebraMap kk g.Eb) x = 0 := by
    rwa [Polynomial.IsRoot.def, Polynomial.eval_map] at hx
  let φ : kk →+* g.vE.integer :=
    (algebraMap kk g.Eb).codRestrict g.vE.integer (fun c => g.valuation_algebraMap_le_one c)
  have hι : (g.vE.integer.subtype).comp φ = algebraMap kk g.Eb := by ext c; rfl
  have hint : IsIntegral g.vE.integer x := ⟨f.map φ, hm.map φ, by
    rw [Polynomial.eval₂_map]
    exact hx'⟩
  have hx1 : g.vE x ≤ 1 := (Valuation.integer.integers g.vE).mem_of_integral hint
  obtain ⟨c, hc⟩ := g.res x hx1
  refine ⟨c, ?_⟩
  by_contra hne
  have h1 := g.triv _ hne
  let X : g.vE.integer := ⟨x, hx1⟩
  obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub X (φ c) (f.map φ)
  have e1 : g.vE.integer.subtype (Polynomial.eval X (f.map φ)) = 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hι]
    exact hx'
  have e2 : g.vE.integer.subtype (Polynomial.eval (φ c) (f.map φ))
      = algebraMap kk g.Eb (f.eval c) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]; rfl
  have e3 := congrArg g.vE.integer.subtype hq
  rw [map_sub, map_mul, map_sub, e1, e2] at e3
  have hv := congrArg g.vE e3
  rw [zero_sub, Valuation.map_neg, h1, map_mul] at hv
  have hlt : g.vE (g.vE.integer.subtype X - g.vE.integer.subtype (φ c)) < 1 := hc
  have hq1 : g.vE (g.vE.integer.subtype q) ≤ 1 := q.2
  exact absurd hv (ne_of_gt ((mul_le_of_le_one_right zero_le hq1).trans_lt hlt))

theorem divisorOfMonomialIsMonomial_realHahnSeriesField {kk : Type u} [Field kk] (gr : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (κ : Type u) [Field κ] [Algebra kk κ] [Algebra gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)]
    [IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)] (p : ℕ) [Fact p.Prime] [CharP kk p] (hH : Desingularization.SemistableReduction.LevelSubrings.IsHahnEmbedding gr κ) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) :=
  haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.InductionOnCorank.isAlgClosed_of_valuedGround gr
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.divisorOfMonomialIsMonomial_of_charP p (Valuation.ext fun c => NNReal.eq (hH.compat c))

theorem inductiveAscent : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AdjoinElementPreservingCorank.{u} := by
  intro hExistsStartingFamily kk _ _ gr κ _ _ _ _ p₀ _ _ hrk hH hFE hFlowExtendsToGauss hAF hTorusInvariantValIsGauss hTS p _ _ _ _ _ hB K₀ j T N a n St hS hc M g A Ψ hC
  exact _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.exists_gaussVariable_extension_of_corank_pos hExistsStartingFamily (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.InductionOnCorank.divisorOfMonomialIsMonomial_realHahnSeriesField gr κ p₀ hH) hFE hFlowExtendsToGauss hAF hTorusInvariantValIsGauss hTS p₀ hrk hH hB St hS hc hC

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.InductionOnCorank
