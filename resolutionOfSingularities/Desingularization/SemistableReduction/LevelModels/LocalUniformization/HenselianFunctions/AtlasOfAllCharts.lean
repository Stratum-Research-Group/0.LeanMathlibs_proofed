import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace EmptyGaussTuple
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isGaussTuple_fin_zero (K : IntermediateField k Ω) : IsGaussTuple w K.val (![] : Fin 0 → Ω) 1 := by
  refine ⟨fun i => i.elim0, fun p d => ?_⟩
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have hp : p = MvPolynomial.C (p.coeff 0) := by
    ext m; rw [Subsingleton.elim m 0, MvPolynomial.coeff_C, if_pos rfl]
  conv_rhs => rw [hp, MvPolynomial.eval₂_C]
  rfl

theorem localizationAtCenter_ring_sup_adjoin_empty {K : IntermediateField k Ω} (C : ValuationChart w K) : localizationAtCenter w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range (![] : Fin 0 → Ω))) = C.R := by
  rw [Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq]
  exact congrArg (fun B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω => (B : Set Ω)) (C.centerSubalgebra_ring)

end EmptyGaussTuple

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsAtlasOfAllCharts [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] : ExistsAtlasOfAllCharts k Ω := by
  intro K hV hE
  have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.atlasOfGaussExtension k Ω (normValuation Ω) K 0 ![] hV hE (EmptyGaussTuple.isGaussTuple_fin_zero K)
  have hK : K ⊔ adjoin k (Set.range (![] : Fin 0 → Ω)) = K := by simp
  revert h
  generalize K ⊔ adjoin k (Set.range (![] : Fin 0 → Ω)) = L at hK ⊢
  subst hK
  rintro ⟨𝒜, e, hR, hX, hle⟩
  refine ⟨𝒜, e, fun i => ?_, hX, hle⟩
  ext f
  rw [hR i f, EmptyGaussTuple.localizationAtCenter_ring_sup_adjoin_empty]
  exact Iff.rfl

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
