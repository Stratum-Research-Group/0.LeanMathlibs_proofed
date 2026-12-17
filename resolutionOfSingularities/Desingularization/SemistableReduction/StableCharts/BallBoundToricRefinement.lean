import Desingularization.SemistableReduction.StableCharts.ToricRefinementAutomorphism
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows

open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra Desingularization.SemistableReduction.Charts

namespace LocalHenselizationToricRefinement

def ExistsGaussProductChart (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (N : ℕ) (a : Fin N → Ω), IsGaussTuple w K.val a 1 →
    ∃ D : MonomialChart w (K ⊔ adjoin k (Set.range a)), D.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range a)) ∧
      D.HasParameters C.x C.y

end LocalHenselizationToricRefinement

open Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem existsStableToricRefinementOfBallBound_of_pointExtends (hToricRefinementMonomial : ExistsToricRefinementMonomial k Ω w) (hP : PrimitiveHenselRootExists k Ω w) (hL : ChartHenselizationClosed k Ω w) (hU : ExistsChartOfAdjoinHenselRoot k Ω w)
    (hE : ChartExtendsSameResidueField k Ω w) (hCP : CoordinateIdealsPrime k Ω w) (hPt : PointExtendsToHenselization k Ω w) (hProd : ExistsGaussProductChart k Ω w) :
    ExistsStableToricRefinementOfBallBound k Ω w := by
  intro K C A N a S n g hG hDen hS hga hyp
  have hPC : ∀ C'' : MonomialChart w K, Nonempty (HenselizationSubalgebra w (C''.R ⊔ Algebra.adjoin k (Set.range a))) := by
    intro C''
    obtain ⟨D, hD, -⟩ := hProd K C'' N a hG
    exact nonempty_henselizationSubalgebra hL D hD
  obtain ⟨D, hD, hDxy⟩ := hProd K C N a hG
  obtain ⟨C', hTC, hMemLocalHenselization⟩ := exists_isToricRefinement_autOrSymm_mem_localHenselization hToricRefinementMonomial hP hU hE hCP hPt hL C hPC D hD hDxy A hDen S hS g
    (fun t => (hga t).1) hyp
  obtain ⟨H⟩ := hPC C'
  refine ⟨C', hTC, fun C'' hC'' t => ?_⟩
  have h1 := hMemLocalHenselization t true
  have h2 := hMemLocalHenselization t false
  simp only [autOrSymm, if_true, Bool.false_eq_true, if_false] at h1 h2
  obtain ⟨hA, hA'⟩ := map_mem_of_isToricRefinement hTC H (g t) (hga t).1 (fun f hf => H.mem_subalgebra_iff.2 (h1.1 f hf))
    (fun i => H.mem_subalgebra_iff.2 (h1.2 i))
  obtain ⟨hB, hB'⟩ := map_mem_of_isToricRefinement hTC H (g t).symm (valuation_symm_apply (hga t).1)
    (fun f hf => H.mem_subalgebra_iff.2 (h2.1 f hf)) (fun i => H.mem_subalgebra_iff.2 (h2.2 i))
  exact stableAt_of_eq_or_isToricRefinement hPC C' (g t) (hga t).1 (hga t).2 (fun f hf => H.mem_subalgebra_iff.1 (hA f hf))
    (fun f hf => H.mem_subalgebra_iff.1 (hB f hf)) (fun i => H.mem_subalgebra_iff.1 (hA' i))
    (fun i => H.mem_subalgebra_iff.1 (hB' i)) C'' hC''

end Desingularization.SemistableReduction.FormalFlows
