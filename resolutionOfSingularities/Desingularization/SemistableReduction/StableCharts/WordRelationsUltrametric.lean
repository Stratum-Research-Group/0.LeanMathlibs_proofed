import Desingularization.SemistableReduction.StableCharts.NearWordEstimates
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.ActionExtension Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation

theorem allWordRelationsHold_of_isUltrametricDist (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    AllWordRelationsHold k Ω := by
  intro p _ _ _ _ _ hB K hFunctionFieldVal N a hG n FF nA ℓA hℓ e Θ Θi TH Lt
  have hK : Algebra.EssFiniteType k K := hFunctionFieldVal.1
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨evalWord_exactWordsLeft_eq_right hB hK hG TH Lt, nearLowerTerms_degree_bounds hp TH, ?_⟩
  obtain ⟨s, hsG⟩ := hB.gauss (adjoinTuple K a) (trdeg_adjoinTuple_finite K a hK) e (fun _ => 1) (fun _ => one_pos)
  set Qs := (Lt.Θ' true).act (adjoinTuple K a).val s
  set L₂ := (adjoinTuple K a ⊔ adjoin k (Set.range s)) ⊔ Qs.fieldRange
  obtain ⟨c, hcG⟩ := hB.gauss L₂ (trdeg_sup_fieldRange_finite hK s Qs) e (fun _ => 1) (fun _ => one_pos)
  have hs : ∀ i, ‖s i‖ ≤ 1 := fun i => ((norm_eq_and_norm_coeff_le_of_isGaussTuple hsG).1 i).le
  have hc : ∀ i, ‖c i‖ ≤ 1 := fun i => ((norm_eq_and_norm_coeff_le_of_isGaussTuple hcG).1 i).le
  have hz₀ : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (Fin.append s c) 1 := by
    have := ProductChartPushforward.isGaussTuple_append hsG (isGaussTuple_of_le (le_sup_left : adjoinTuple K a ⊔ adjoin k (Set.range s) ≤ L₂) hcG)
    have e1 : Fin.append (fun _ : Fin e => (1 : ℝ≥0)) (fun _ : Fin e => (1 : ℝ≥0)) = 1 := by
      funext i
      exact Fin.addCases (fun i => by rw [Fin.append_left]; rfl) (fun i => by rw [Fin.append_right]; rfl) i
    rwa [e1] at this
  have hc0 : IsGaussTuple (normValuation Ω) L₂.val ![c ⟨0, Lt.he⟩] 1 := by
    have := isGaussTuple_comp_injective hcG (e := fun _ : Fin 1 => (⟨0, Lt.he⟩ : Fin e))
      (fun x y _ => Subsingleton.elim x y)
    convert this using 1 <;> funext i <;> fin_cases i <;> rfl
  have hL1 : (adjoinTuple K a).val.fieldRange ≤ L₂ := by
    rw [IntermediateField.fieldRange_val]; exact le_sup_left.trans le_sup_left
  have hL2 : Qs.fieldRange ≤ L₂ := le_sup_right
  have hall := exists_norm_evalWord_nearWords_sub_le hp hB hK hG TH Lt hℓ hs hc hL1 hL2 hc0
  set π := Desingularization.HenselianFunctions.evalPoint (restrictPoint (adjoinTuple K a).val (adjoinValuation K a).integer) (Fin.append s c)
  have hq : 0 < p ^ TH.D := pos_of_ne_zero (pow_ne_zero _ (by omega))
  set S : Fin (1 + n + n + nA) → Set (Fin e → Ω) := fun r =>
    {z' | ∀ l, z' l ^ (p ^ TH.D) + eval₂ π z' (nearLowerTerms (nA := nA) TH r l) = 0}
  have hfin : ∀ r, (S r).Finite := fun r => finite_solutions_pow_add_eval₂ hq (nearLowerTerms (nA := nA) TH r) (fun l => nearLowerTerms_degree_bounds hp TH r l) π
  set T : Set (Fin (1 + n + n + nA) × (Fin e → Ω)) := {x | x.2 ∈ S x.1}
  have hT : T.Finite := (Set.finite_univ.prod (Set.finite_iUnion hfin)).subset fun x hx =>
    ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨x.1, hx⟩⟩
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_uniform_lt_one_of_finite T hT (fun x θ => ∀ f,
      ‖evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsLeft n nA e x.1) (Fin.append (Fin.append s c) x.2) (adjoinTuple K a).val f -
        evalWord (fun i s Q => (letters Lt i).act Q s) (nearWordsRight n nA e x.1) (Fin.append (Fin.append s c) x.2) (adjoinTuple K a).val f‖
        ≤ θ * ‖(f : Ω)‖)
    (fun x θ θ' h hx f => (hx f).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    (fun x hx => hall x.1 x.2 hx)
  refine ⟨⟨θ, hθ0⟩, by exact_mod_cast hθ1, Fin.append s c, isGaussPoint_of_isGaussTuple (adjoinTuple K a) hz₀, fun r z' hz' f => ?_⟩
  have h := hθ (r, z') hz' f
  change _ ≤ _ * ‖(f : Ω)‖₊
  rw [← NNReal.coe_le_coe]
  push_cast
  exact h

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
