import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementEquiv
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace HenselizationSubalgebra
def ExistsProductChartOfGaussTuple (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (N : ℕ) (a : Fin N → Ω), IsGaussTuple w K.val a 1 →
    ∃ D : ValuationChart w (K ⊔ adjoin k (Set.range a)), D.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a)) ∧
      D.HasParameters C.x C.y ∧ D.HasPiAndComplementaryParameter C.π C.x0
end HenselizationSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem existsToricRefinementEventuallyStable_of (hMonomialOfConstantNormOnBall : MonomialOfConstantNormOnBall k Ω w) (hP : HenselizationHasPrimitiveHenselRoot k Ω w) (hL : ChartHenselizationIsLocalIdempotent k Ω w) (hU : ChartExtendsAlongHenselRoot k Ω w)
    (hE : ChartExtendsSameResidue k Ω w) (hPt : PointExtendsToHenselization k Ω w) (hProd : ExistsProductChartOfGaussTuple k Ω w) :
    ExistsToricRefinementEventuallyStable k Ω w := by
  intro K C A N a S n g hG hDen hS hga hyp
  have hPC : ∀ C'' : ValuationChart w K, Nonempty (HenselizationSubalgebra w (C''.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a))) := fun C'' => by
    obtain ⟨D, hD, -⟩ := hProd K C'' N a hG; exact nonempty_henselizationSubalgebra hL D hD
  obtain ⟨D, hD, hDxy, hDπ⟩ := hProd K C N a hG
  obtain ⟨C', hTC, hMemLocalHenselization⟩ := exists_isToricRefinement_equivOrSymm_mem_localHenselization hMonomialOfConstantNormOnBall hP hU hE hPt hL C hPC D hD hDxy hDπ A hDen S hS g
    (fun t => (hga t).1) hyp
  obtain ⟨H⟩ := hPC C'
  refine ⟨C', hTC, fun C'' hC'' t => ?_⟩
  have h1 := hMemLocalHenselization t true
  have h2 := hMemLocalHenselization t false
  simp only [equivOrSymm, if_true, Bool.false_eq_true, if_false] at h1 h2
  obtain ⟨hA, hA'⟩ := map_mem_of_isToricRefinement hTC H (g t) (hga t).1 (fun f hf => H.mem_iff.2 (h1.1 f hf))
    (fun i => H.mem_iff.2 (h1.2 i))
  obtain ⟨hB, hB'⟩ := map_mem_of_isToricRefinement hTC H (g t).symm (valuation_symm_apply (hga t).1) (fun f hf => H.mem_iff.2 (h2.1 f hf))
    (fun i => H.mem_iff.2 (h2.2 i))
  exact isStableUnder_of_isToricRefinement hPC C' (g t) (hga t).1 (hga t).2 (fun f hf => H.mem_iff.1 (hA f hf))
    (fun f hf => H.mem_iff.1 (hB f hf)) (fun i => H.mem_iff.1 (hA' i)) (fun i => H.mem_iff.1 (hB' i)) C'' hC''

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
