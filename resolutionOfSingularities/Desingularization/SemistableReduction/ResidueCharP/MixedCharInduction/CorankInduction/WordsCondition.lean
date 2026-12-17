import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.WordEvaluationProperty
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.WordsConditionDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
open IntermediateField
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.TowerData
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding PushTowerOverChart.AllWordsSatisfyRelations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart hiding AllWordsSatisfyRelations wordEvaluationProperty
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding PushTowerOverChart.AllWordsSatisfyRelations
open Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
theorem wordsCondition (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    WordsCondition k Ω := by
  intro p _ hp1 _ _ _ hB K hRankOneValuedFunctionField N a hG n FF nA ℓA hℓ e Θ Θi TH Lt
  have hK : Algebra.EssFiniteType k K := hRankOneValuedFunctionField.1
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨evalWord_exactPairLeft_eq_exactPairRight hB hK hG TH Lt, nearLowerTerms_degree_bound hp TH, ?_⟩
  obtain ⟨s, hsG⟩ := hB.gauss (adjoinParams K a) (trdeg_adjoinParams_lt_countable_cardinal K a hK) e (fun _ => 1) (fun _ => one_pos)
  set Qs := (Lt.Θ' true).act (adjoinParams K a).val s
  set L₂ := (adjoinParams K a ⊔ adjoin k (Set.range s)) ⊔ Qs.fieldRange
  obtain ⟨c, hcG⟩ := hB.gauss L₂ (finite_trdeg_sup_fieldRange hK s Qs) e (fun _ => 1) (fun _ => one_pos)
  have hs : ∀ i, ‖s i‖ ≤ 1 := fun i => ((norm_le_norm_eval₂_of_isGaussTuple hsG).1 i).le
  have hc : ∀ i, ‖c i‖ ≤ 1 := fun i => ((norm_le_norm_eval₂_of_isGaussTuple hcG).1 i).le
  have hz₀ : IsGaussTuple (normValuation Ω) (adjoinParams K a).val (Fin.append s c) 1 := by
    have := CompatibleFamilies.isGaussTuple_append hsG (isGaussTuple_of_le (le_sup_left : adjoinParams K a ⊔ adjoin k (Set.range s) ≤ L₂) hcG)
    have e1 : Fin.append (fun _ : Fin e => (1 : ℝ≥0)) (fun _ : Fin e => (1 : ℝ≥0)) = 1 := by
      funext i
      exact Fin.addCases (fun i => by rw [Fin.append_left]; rfl) (fun i => by rw [Fin.append_right]; rfl) i
    rwa [e1] at this
  have hc0 : IsGaussTuple (normValuation Ω) L₂.val ![c ⟨0, Lt.he⟩] 1 := by
    have := isGaussTuple_comp_of_injective hcG (e := fun _ : Fin 1 => (⟨0, Lt.he⟩ : Fin e))
      (fun x y _ => Subsingleton.elim x y)
    convert this using 1 <;> funext i <;> fin_cases i <;> rfl
  have hL1 : (adjoinParams K a).val.fieldRange ≤ L₂ := by
    rw [IntermediateField.fieldRange_val]; exact le_sup_left.trans le_sup_left
  have hL2 : Qs.fieldRange ≤ L₂ := le_sup_right
  have hall := exists_close_evalWord_nearPair hp hB hK hG TH Lt hℓ hs hc hL1 hL2 hc0
  set π := evalPoint (restrictPoint (adjoinParams K a).val (adjoinValuation K a).integer) (Fin.append s c)
  have hq : 0 < p ^ TH.D := pos_of_ne_zero (pow_ne_zero _ (by omega))
  set S : Fin (1 + n + n + nA) → Set (Fin e → Ω) := fun r =>
    {z' | ∀ l, z' l ^ (p ^ TH.D) + eval₂ π z' (nearLowerTerms (nA := nA) TH r l) = 0}
  have hfin : ∀ r, (S r).Finite := fun r => finite_solutions_of_lowerTermsDegreeBound hq (nearLowerTerms (nA := nA) TH r) (fun l => nearLowerTerms_degree_bound hp TH r l) π
  set T : Set (Fin (1 + n + n + nA) × (Fin e → Ω)) := {x | x.2 ∈ S x.1}
  have hT : T.Finite := (Set.finite_univ.prod (Set.finite_iUnion hfin)).subset fun x hx =>
    ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨x.1, hx⟩⟩
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_uniform_lt_one_of_finite T hT (fun x θ => ∀ f,
      ‖evalWord (fun i s Q => (letters Lt i).act Q s) (nearPairLeft n nA e x.1) (Fin.append (Fin.append s c) x.2) (adjoinParams K a).val f -
        evalWord (fun i s Q => (letters Lt i).act Q s) (nearPairRight n nA e x.1) (Fin.append (Fin.append s c) x.2) (adjoinParams K a).val f‖
        ≤ θ * ‖(f : Ω)‖)
    (fun x θ θ' h hx f => (hx f).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    (fun x hx => hall x.1 x.2 hx)
  refine ⟨⟨θ, hθ0⟩, by exact_mod_cast hθ1, Fin.append s c, isGaussPoint_of_isGaussTuple (adjoinParams K a) hz₀, fun r z' hz' f => ?_⟩
  have h := hθ (r, z') hz' f
  change _ ≤ _ * ‖(f : Ω)‖₊
  rw [← NNReal.coe_le_coe]
  push_cast
  exact h

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.TowerData
