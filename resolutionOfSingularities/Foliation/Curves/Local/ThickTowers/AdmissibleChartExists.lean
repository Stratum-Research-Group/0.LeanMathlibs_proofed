import Foliation.Curves.Local.ThickTowers.FinalChartExponents

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace RuleIngredients
variable (I : RuleIngredients F T)

def PositiveExponentsInMaxIdeal (c : TowerChart F T) : Prop :=

  (∀ p : T.Index, 0 < I.centreDivisibilityExponent c.dataPairs p - I.baseChart.radius p ∧ F.valuePow (I.centreDivisibilityExponent c.dataPairs p - I.baseChart.radius p) ∈ normLtOneInSubalgebra (c.stageRing 0)) ∧

  (∀ p : T.Index, c.radius p ≠ I.baseChart.radius p → 0 < c.radius p - I.baseChart.radius p ∧
      F.valuePow (c.radius p - I.baseChart.radius p) ∈ normLtOneInSubalgebra (c.stageRing 0)) ∧

  (∀ p : T.Index, I.tieCount ≤ p.1.val → 0 < I.remainderExponent p - c.radius p - I.rescaledSplitOrder c.dataPairs ∧
      F.valuePow (I.remainderExponent p - c.radius p - I.rescaledSplitOrder c.dataPairs) ∈ normLtOneInSubalgebra (c.stageRing 0)) ∧

  (∀ p s : T.Index, I.tieCount ≤ s.1.val → s.1.val < p.1.val → ∀ l ≤ T.numBlocks,
      0 < -c.radius p + I.centreDivisibilityExponent c.dataPairs p - I.baseChart.radius s - I.exponentShiftBelow c.dataPairs l + I.remainderExponent s - I.rescaledSplitOrder c.dataPairs ∧
      F.valuePow (-c.radius p + I.centreDivisibilityExponent c.dataPairs p - I.baseChart.radius s - I.exponentShiftBelow c.dataPairs l + I.remainderExponent s - I.rescaledSplitOrder c.dataPairs) ∈
        normLtOneInSubalgebra (c.stageRing 0)) ∧

  (∀ p : T.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs ≠ 0 → 0 < addValReal (I.constantPartFn p c.dataPairs) - I.rescaledSplitOrder c.dataPairs ∧
      F.valuePow (addValReal (I.constantPartFn p c.dataPairs) - I.rescaledSplitOrder c.dataPairs) ∈ normLtOneInSubalgebra (c.stageRing 0)) ∧

  (I.coeffsVanish = true → ∀ p p' : T.Index, I.Consecutive p p' → 0 < c.radius p' - c.radius p - I.rescaledSplitOrder c.dataPairs ∧
      F.valuePow (c.radius p' - c.radius p - I.rescaledSplitOrder c.dataPairs) ∈ normLtOneInSubalgebra (c.stageRing 0)) ∧

  (I.coeffsVanish = false → ∀ p : T.Index, p.1.val + 1 = I.tieCount → 0 < -I.φ' - c.radius p ∧
      F.valuePow (-I.φ' - c.radius p) ∈ normLtOneInSubalgebra (c.stageRing 0)) ∧

  (∀ l ≤ T.numBlocks, 0 < I.lowPartExponent - I.exponentShiftBelow c.dataPairs l - I.rescalingExponent c.dataPairs ∧
      F.valuePow (I.lowPartExponent - I.exponentShiftBelow c.dataPairs l - I.rescalingExponent c.dataPairs) ∈ normLtOneInSubalgebra (c.stageRing 0))

section Post
variable {I} (H : I.NumericFacts) (hF : F.IsMonomialFrame) (hΓ : divisibleValueGroup K ≠ ⊥) (hT : T.IsBlockTower F)
  (hR0 : I.baseChart.IsTowerChart) {c : TowerChart F T} (hc : c.IsTowerChart)
  (hadm : ∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) (hm : (toPrimitiveRules F I.requirementRules).Meets c)

include H hF hΓ hT hR0 hc hadm hm in

theorem positiveExponentsInMaxIdeal (hL13 : ChartLatticeComparison K F)
    (hkapGen : I.baseChart.residueField = IntermediateField.adjoin k (Set.range F.residueCoord ∪ (I.residueGenerators : Set Ω)))
    (hD1 : ValueGroupAndRankBounds K F)
    (hGval : ∀ p : T.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs ≠ 0 → I.φ' < addValReal (I.constantPartFn p c.dataPairs)) :
    I.PositiveExponentsInMaxIdeal c := by
  have hρΓ : ∀ p : T.Index, c.radius p ∈ divisibleValueGroup K := fun p => (hc.isBlockData p.1 p.2).2.1
  have hρ0Γ : ∀ p : T.Index, I.baseChart.radius p ∈ divisibleValueGroup K := fun p => (hR0.isBlockData p.1 p.2).2.1
  have hN' := fun p => I.centreDivisibilityExponent_spec hc hadm hΓ hR0 H.baseChart_gap_le p
  have hσ := fun l => exponentShiftBelow_nonneg_le H hF hΓ hT hR0 hc hadm hm hL13 hkapGen l
  have hσΓ : ∀ l, I.exponentShiftBelow c.dataPairs l ∈ divisibleValueGroup K := fun l =>
    sum_sub_mem (divisibleValueGroup K) _ _ _ fun p _ => ⟨hρΓ p, hρ0Γ p⟩
  obtain ⟨hγΓ, -, hγ1, -, hγτ, hγa⟩ := rescalingExponent_spec H hF hc hadm hm
  obtain ⟨egw, hgw0, hgwμ, hgwb⟩ := rescalingExponent_sub_phi_bounds H hF hc hadm hGval
  have hφ2Γ : I.rescaledSplitOrder c.dataPairs ∈ divisibleValueGroup K := (divisibleValueGroup K).sub_mem hγΓ H.splitFactor_val_mem
  have hρb : ∀ p, c.radius p < I.breadth p := fun p => I.chart_rho_lt_breadth hc H.breadth_eq p
  have hρ0b : ∀ p, I.baseChart.radius p < I.breadth p := fun p => I.chart_rho_lt_breadth hR0 H.breadth_eq p
  have hrd : ∀ p, dataExponent c.dataPairs p = c.radius p := fun p => rfl
  have hημ := H.eta_lt_mu_div_ten
  have hμ := H.mu_pos
  have hμτ := H.mu_le_tau_div_four
  refine ⟨fun p => ?_, fun p hne => ?_, fun p hp => ?_, fun p s hs hsp l hl => ?_, fun p hp hG0 => ?_,
    fun hB p p' hpp => ?_, fun hB p hp => ?_, fun l hl => ?_⟩
  ·
    have h1 : 0 < I.centreDivisibilityExponent c.dataPairs p - I.baseChart.radius p := by
      have := (hN' p).2.1; have := le_max_right (I.breadth p - I.η0) (I.baseChart.radius p)
      simp only [centreDivisibilityExponentLowerBound] at *; linarith
    exact ⟨h1, I.xpow_mem_normLtOneInSubalgebra_of_positiveExponent_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p (by unfold baseIndexItems; simp))
      ((divisibleValueGroup K).sub_mem (hN' p).1 (hρ0Γ p)) h1⟩
  · have h1 : 0 < c.radius p - I.baseChart.radius p := sub_pos.2 (lt_of_le_of_ne (baseChart_rho_le hadm p) (Ne.symm hne))
    exact ⟨h1, I.xpow_mem_normLtOneInSubalgebra_of_positiveExponent_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p (by unfold baseIndexItems; simp [hrd]))
      ((divisibleValueGroup K).sub_mem (hρΓ p) (hρ0Γ p)) h1⟩
  · have h1 : 0 < I.remainderExponent p - c.radius p - I.rescaledSplitOrder c.dataPairs := by
      have := H.remainderExponent_gt p hp; have := hρb p; linarith
    refine ⟨h1, I.xpow_mem_normLtOneInSubalgebra_of_positiveExponent_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p (I.mem_baseIndexItems_of_mem_baseCoordItems hp ?_))
      ((divisibleValueGroup K).sub_mem ((divisibleValueGroup K).sub_mem (H.remainderExponent_mem p hp) (hρΓ p)) hφ2Γ) h1⟩
    unfold baseCoordItems; simp [hrd]
  · have hp : I.tieCount ≤ p.1.val := by omega
    have h1 : 0 < -c.radius p + I.centreDivisibilityExponent c.dataPairs p - I.baseChart.radius s - I.exponentShiftBelow c.dataPairs l + I.remainderExponent s - I.rescaledSplitOrder c.dataPairs := by
      have := (hN' p).2.1; have := le_max_left (I.breadth p - I.η0) (I.baseChart.radius p)
      have := H.remainderExponent_gt s hs; have := hρb p; have := hρ0b s; have := (hσ l).2
      simp only [centreDivisibilityExponentLowerBound] at *; linarith
    refine ⟨h1, I.xpow_mem_normLtOneInSubalgebra_of_positiveExponent_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p (I.mem_baseIndexItems_of_mem_baseCoordItems hp ?_)) ?_ h1⟩
    · unfold baseCoordItems
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, mem_indexList s, ?_⟩))
      rw [if_pos ⟨hs, hsp⟩]
      exact List.mem_map.2 ⟨l, List.mem_range.2 (by omega), rfl⟩
    · refine (divisibleValueGroup K).sub_mem ((divisibleValueGroup K).add_mem ((divisibleValueGroup K).sub_mem ((divisibleValueGroup K).sub_mem
        ((divisibleValueGroup K).add_mem ((divisibleValueGroup K).neg_mem (hρΓ p)) (hN' p).1) (hρ0Γ s)) (hσΓ l))
        (H.remainderExponent_mem s hs)) hφ2Γ
  ·
    have hGΓ : addValReal (I.constantPartFn p c.dataPairs) ∈ divisibleValueGroup K := hD1.1 _ hG0
    have h1 : 0 < addValReal (I.constantPartFn p c.dataPairs) - I.rescaledSplitOrder c.dataPairs := by
      have hv := hGval p hp hG0
      cases hB : I.coeffsVanish
      · have := hγa hB; linarith
      · obtain ⟨-, -, hle⟩ := minGapDifference_spec H hadm hB hGval
        have hx : addValReal (I.constantPartFn p c.dataPairs) - I.φ' ∈ I.gapDifferences c.dataPairs := by
          classical
          unfold gapDifferences
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, by simp [hp, hG0], rfl⟩)
        have := hle _ hx; have := hgwb hB; linarith
    refine ⟨h1, I.xpow_mem_normLtOneInSubalgebra_of_positiveExponent_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p (I.mem_baseIndexItems_of_mem_baseCoordItems hp ?_)) ((divisibleValueGroup K).sub_mem hGΓ hφ2Γ) h1⟩
    unfold baseCoordItems
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (by rw [if_neg hG0]; simp)))
  ·
    have hp : I.tieCount ≤ p.1.val := hpp.1
    have h1 : 0 < c.radius p' - c.radius p - I.rescaledSplitOrder c.dataPairs := by
      obtain ⟨-, -, hle⟩ := minGapDifference_spec H hadm hB hGval
      have hx : I.gap c.dataPairs p - I.gap c.dataPairs p' ∈ I.gapDifferences c.dataPairs := by
        classical
        unfold gapDifferences
        exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(p, p'), by simp [hpp], rfl⟩)
      have h2 := hle _ hx
      have h3 := hgwb hB
      have hb1 := H.breadth_eq_add_mul p hp
      have hb2 := H.breadth_eq_add_mul p' (hpp.2.1 ▸ hp)
      have hβ : I.β p'.1 = I.β p.1 := by rw [hpp.2.1]
      have ht : ((p'.2.val : ℕ) : ℝ) = (p.2.val : ℝ) + 1 := by rw [hpp.2.2]; push_cast; ring
      rw [hβ, ht] at hb2
      simp only [gap, hrd] at h2
      have egw' := egw
      simp only [rescaledSplitOrder] at egw' ⊢
      nlinarith
    refine ⟨h1, I.xpow_mem_normLtOneInSubalgebra_of_positiveExponent_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p (I.mem_baseIndexItems_of_mem_baseCoordItems hp ?_))
      ((divisibleValueGroup K).sub_mem ((divisibleValueGroup K).sub_mem (hρΓ p') (hρΓ p)) hφ2Γ) h1⟩
    unfold baseCoordItems
    refine List.mem_append_right _ ?_
    rw [if_pos hB]
    exact List.mem_flatMap.2 ⟨p', mem_indexList p', by rw [if_pos hpp]; simp [hrd]⟩
  ·
    have h1 : 0 < -I.φ' - c.radius p := by have := H.tie_breadth_eq p hp; have := hρb p; linarith
    have hφ'Γ : I.φ' ∈ divisibleValueGroup K := by
      have e : I.φ' = I.φ - addValReal I.splitFactor := by linarith [H.splitFactor_val_add]
      rw [e]; exact (divisibleValueGroup K).sub_mem (H.phi_mem_of_not_coeffsVanish hB) H.splitFactor_val_mem
    refine ⟨h1, I.xpow_mem_normLtOneInSubalgebra_of_positiveExponent_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p ?_)
      ((divisibleValueGroup K).sub_mem ((divisibleValueGroup K).neg_mem hφ'Γ) (hρΓ p)) h1⟩
    unfold baseIndexItems
    exact List.mem_append_right _ (by rw [if_pos ⟨hB, hp⟩]; simp [hrd])
  ·
    have h1 : 0 < I.lowPartExponent - I.exponentShiftBelow c.dataPairs l - I.rescalingExponent c.dataPairs := by
      have := H.lowPartExponent_gt; have := (hσ l).2; linarith
    exact ⟨h1, I.xpow_mem_normLtOneInSubalgebra_of_positiveExponent_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseTruncationItems hl (by simp [baseTruncationItems]))
      ((divisibleValueGroup K).sub_mem ((divisibleValueGroup K).sub_mem H.lowPartExponent_mem (hσΓ l)) hγΓ) h1⟩

theorem mem_normLtOneInSubalgebra_top_of_mem_normLtOneInSubalgebra_zero (c : TowerChart F T) {z : Ω} (hz : z ∈ normLtOneInSubalgebra (c.stageRing 0)) : z ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) :=
  ⟨chart_ring_mono c (Nat.zero_le _) hz.1, hz.2⟩

include hF hT hc hm in

theorem xpow_mul_evalAlong_remainder_mem_chart (hL9 : ChartEvaluationProperties K F)
    (hQ3 : ∀ p : T.Index, I.tieCount ≤ p.1.val → ChartRequirement.IsAllowed F (T.stageField F T.numBlocks) (ChartRequirement.boundedPole (I.remainderPoleBound p) (I.remainder p))) :
    ∀ p : T.Index, I.tieCount ≤ p.1.val → I.remainderPoleBound p ∈ c.lattice ∧ ∀ l ≤ T.numBlocks,
      F.valuePow (I.remainderPoleBound p) * evalAlong F T c.dataPairs (I.remainderPoleBound p) l T.numBlocks (I.remainder p) ∈ c.stageRing l := by
  intro p hp
  have hit : ChartRequirement.boundedPole (I.remainderPoleBound p) (I.remainder p) ∈ I.requirementRules T.numBlocks c.dataPairs := by
    refine I.mem_chartRequirementRules_top_of_mem_topLevelItems ?_
    unfold topLevelItems
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, mem_indexList p, ?_⟩))
    rw [if_pos hp]; simp
  obtain ⟨-, hx, hCl⟩ := holdsIn_of_meets_toPrimitiveRules hF I.requirementRules c hm le_rfl hit (hQ3 p hp)
  exact ⟨hCl, xpow_mul_evalAlong_mem_chart hF hL9 hT c hc (hQ3 p hp).1 hx⟩

include hF hm in

theorem constantPartFn_eq_zero_or_monoUnit (hD1 : ValueGroupAndRankBounds K F) (hGmem : ∀ p : T.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs ∈ T.stageField F p.1) :
    ∀ p : T.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs = 0 ∨ c.IsMonomialTimesUnit p.1.val (addValReal (I.constantPartFn p c.dataPairs)) (I.constantPartFn p c.dataPairs) := by
  intro p hp
  set G := I.constantPartFn p c.dataPairs with hGdef
  have hit : ChartRequirement.monomialUnit G ∈ I.requirementRules p.1.val c.dataPairs :=
    I.mem_chartRequirementRules_of_mem_indexItems p rfl (by unfold indexItems; rw [if_pos hp]; simp [hGdef])
  refine holdsIn_of_meets_toPrimitiveRules hF I.requirementRules c hm (le_of_lt p.1.2) hit ?_
  by_cases hG0 : G = 0
  · exact Or.inl hG0
  · right
    have hv : addValReal G ∈ divisibleValueGroup K := hD1.1 _ hG0
    have hGn : ‖G‖ = Real.exp (-addValReal G) := by
      unfold addValReal; rw [neg_neg, Real.exp_log (norm_pos_iff.2 hG0)]
    have hL0 : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ T.stageField F p.1 := fun γ hγ =>
      BlockTower.L_mono T F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF hγ)
    refine ⟨hv, ⟨mul_mem (hL0 _ ((divisibleValueGroup K).neg_mem hv)) (hGmem p hp), ?_⟩,
      ⟨mul_mem (hL0 _ hv) (inv_mem (hGmem p hp)), ?_⟩⟩
    · rw [norm_mul, Derivations.norm_xpow hF ((divisibleValueGroup K).neg_mem hv), hGn, neg_neg, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero]
    · rw [norm_mul, Derivations.norm_xpow hF hv, norm_inv, hGn, ← Real.exp_neg, neg_neg, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero]

include hF hm in

theorem holdsIn_top_of_mem_topLevelItems : ∀ it ∈ I.topLevelItems, ChartRequirement.IsAllowed F (T.stageField F T.numBlocks) it → ChartRequirement.HoldsIn c T.numBlocks it :=
  fun _ hit hok => holdsIn_of_meets_toPrimitiveRules hF I.requirementRules c hm le_rfl (I.mem_chartRequirementRules_top_of_mem_topLevelItems hit) hok

include hF hm in

theorem holdsIn_boundedPole_baseCentre (p : T.Index) (hok : ChartRequirement.IsAllowed F (T.stageField F p.1) (ChartRequirement.boundedPole (I.centrePoleBound p) (I.baseChart.center p))) :
    ChartRequirement.HoldsIn c p.1.val (ChartRequirement.boundedPole (I.centrePoleBound p) (I.baseChart.center p)) :=
  holdsIn_of_meets_toPrimitiveRules hF I.requirementRules c hm (le_of_lt p.1.2) (I.mem_chartRequirementRules_of_mem_indexItems p rfl (by unfold indexItems; simp)) hok

end Post

theorem exists_admissible_chart_meets_rules (H : I.NumericFacts) (hF : F.IsMonomialFrame) (hΓ : divisibleValueGroup K ≠ ⊥) (hT : T.IsBlockTower F)
    (hOC : ExistsChartWithRequirements K F) (hL9 : ChartEvaluationProperties K F) (hL13 : ChartLatticeComparison K F) (hD1 : ValueGroupAndRankBounds K F)
    (hR0 : I.baseChart.IsTowerChart)
    (hkapGen : I.baseChart.residueField = IntermediateField.adjoin k (Set.range F.residueCoord ∪ (I.residueGenerators : Set Ω)))
    (hG : ∀ p : T.Index, DependsOnlyAbove p.1.val (I.constantPartFn p))
    (hQ3 : ∀ p : T.Index, I.tieCount ≤ p.1.val → ChartRequirement.IsAllowed F (T.stageField F T.numBlocks) (ChartRequirement.boundedPole (I.remainderPoleBound p) (I.remainder p)))
    (hGval : ∀ c : TowerChart F T, c.IsTowerChart → (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      (toPrimitiveRules F I.requirementRules).Meets c →
      ∀ p : T.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs ≠ 0 → I.φ' < addValReal (I.constantPartFn p c.dataPairs))
    (hGmem : ∀ c : TowerChart F T, c.IsTowerChart → (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      (toPrimitiveRules F I.requirementRules).Meets c → ∀ p : T.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs ∈ T.stageField F p.1)
    (Q : ℝ → RequirementRules T) (hQ : ∀ γ, (Q γ).IsAdmissible F)
    (hind : ∀ γ γ' j, 1 ≤ j → (Q γ).required j = (Q γ').required j ∧ (Q γ).latticeExponents j = (Q γ').latticeExponents j ∧
      (Q γ).maxIdealExponents j = (Q γ').maxIdealExponents j ∧ (Q γ).residueConstants j = (Q γ').residueConstants j) :
    ∃ c : TowerChart F T, c.IsTowerChart ∧
      (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) ∧
      (toPrimitiveRules F I.requirementRules).Meets c ∧ (Q (I.rescalingExponent c.dataPairs)).Meets c ∧
      ((∀ p, I.baseChart.normalizedCoord p ∈ c.stageRing T.numBlocks) ∧ I.baseChart.lattice ≤ c.lattice ∧ I.baseChart.residueField ≤ c.residueField) ∧
      (∀ p : T.Index, I.baseChart.normalizedCoord p ∈ c.stageRing (p.1.val + 1)) ∧
      (I.rescalingExponent c.dataPairs ∈ divisibleValueGroup K ∧ I.rescalingExponent c.dataPairs ∈ c.lattice ∧ I.φ ≤ I.rescalingExponent c.dataPairs ∧
        I.rescalingExponent c.dataPairs < I.φ + I.exponentMargin ∧ I.rescalingExponent c.dataPairs - I.φ < I.τ / 4 ∧
        (I.coeffsVanish = false → I.rescalingExponent c.dataPairs = I.φ) ∧
        (I.coeffsVanish = true → ∀ w : T.Index, w.1.val + 1 = I.tieCount →
          I.rescalingExponent c.dataPairs = I.φ + (I.breadth w - c.radius w) ∧ I.φ < I.rescalingExponent c.dataPairs)) ∧
      (I.coeffsVanish = true → 0 < I.minGapDifference c.dataPairs) ∧
      (∀ p : T.Index, I.centreDivisibilityExponent c.dataPairs p ∈ divisibleValueGroup K ∧ I.centreDivisibilityExponentLowerBound p < I.centreDivisibilityExponent c.dataPairs p ∧
        ((I.centreDivisibilityExponent c.dataPairs p : ℝ) : EReal) ≤ addVal (I.centreOffset c.dataPairs p)) ∧
      (∀ l, 0 ≤ I.exponentShiftBelow c.dataPairs l ∧ I.exponentShiftBelow c.dataPairs l ≤ I.η0) ∧
      I.PositiveExponentsInMaxIdeal c ∧
      (∀ p : T.Index, I.tieCount ≤ p.1.val → I.remainderPoleBound p ∈ c.lattice ∧ ∀ l ≤ T.numBlocks,
        F.valuePow (I.remainderPoleBound p) * evalAlong F T c.dataPairs (I.remainderPoleBound p) l T.numBlocks (I.remainder p) ∈ c.stageRing l) ∧
      (∀ p : T.Index, I.tieCount ≤ p.1.val →
        I.constantPartFn p c.dataPairs = 0 ∨ c.IsMonomialTimesUnit p.1.val (addValReal (I.constantPartFn p c.dataPairs)) (I.constantPartFn p c.dataPairs)) := by
  have hφ'Γ : I.coeffsVanish = false → I.φ' ∈ divisibleValueGroup K := fun hB => by
    have e : I.φ' = I.φ - addValReal I.splitFactor := by linarith [H.splitFactor_val_add]
    rw [e]; exact (divisibleValueGroup K).sub_mem (H.phi_mem_of_not_coeffsVanish hB) H.splitFactor_val_mem
  obtain ⟨c, hc, hadm, hmeet⟩ := I.exists_chart_meets_ruleFamily hΓ hOC hT hR0 H.breadth_eq hG H.breadth_eq_add_mul hφ'Γ H.exponentMargin_pos H.tau_pos Q hQ
  obtain ⟨hm, hmQ⟩ := meets_and_of_meets_union hmeet
  have hGv := hGval c hc hadm hm
  refine ⟨c, hc, hadm, hm, meets_of_meets_withDataExponent Q hind I.rescalingExponent 0 c hmQ,
    baseChart_coord_mem_and_lattice_le H hF hΓ hR0 hc hadm hm hkapGen, I.baseChart_coord_mem_ring_succ hF hc hadm hm hΓ hR0 H.baseChart_gap_le, ?_,
    fun hB => (minGapDifference_spec H hadm hB hGv).1, I.centreDivisibilityExponent_spec hc hadm hΓ hR0 H.baseChart_gap_le,
    exponentShiftBelow_nonneg_le H hF hΓ hT hR0 hc hadm hm hL13 hkapGen,
    positiveExponentsInMaxIdeal H hF hΓ hT hR0 hc hadm hm hL13 hkapGen hD1 hGv,
    xpow_mul_evalAlong_remainder_mem_chart hF hT hc hm hL9 hQ3, constantPartFn_eq_zero_or_monoUnit hF hm hD1 (hGmem c hc hadm hm)⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rescalingExponent_spec H hF hc hadm hm
  refine ⟨h1, h2, h3, h4, h5, h6, fun hB w hw => ?_⟩
  obtain ⟨e, hpos, -⟩ := rescalingExponent_eq_of_coeffsVanish H hc hadm hB hw
  exact ⟨e, by rw [e]; linarith⟩

end RuleIngredients

end Foliation.Curves.Local.ThickTowers
