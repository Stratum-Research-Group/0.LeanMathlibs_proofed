import Foliation.Curves.Local.ThickTowers.FinalChartProperties

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace RuleIngredients
variable (I : RuleIngredients F T)

structure NumericFacts : Prop where

  baseChart_eta : I.baseChart.totalGap = ((I.η0 : ℝ) : EReal)

  eta_lt_mu_div_ten : I.η0 < I.μ / 10

  mu_pos : 0 < I.μ
  mu_le_tau_div_four : I.μ ≤ I.τ / 4

  remainderExponent_mem : ∀ p : T.Index, I.tieCount ≤ p.1.val → I.remainderExponent p ∈ divisibleValueGroup K
  remainderExponent_gt : ∀ p : T.Index, I.tieCount ≤ p.1.val → I.breadth p + I.φ' + I.μ - 2 * I.η0 < I.remainderExponent p

  lowPartExponent_mem : I.lowPartExponent ∈ divisibleValueGroup K
  lowPartExponent_gt : I.φ + 3 * I.τ / 4 < I.lowPartExponent

  splitFactor_val_add : addValReal I.splitFactor + I.φ' = I.φ
  splitFactor_val_mem : addValReal I.splitFactor ∈ divisibleValueGroup K

  tie_breadth_eq : ∀ p : T.Index, p.1.val + 1 = I.tieCount → I.breadth p = -I.φ'

  tie_block_singleton : I.coeffsVanish = true → ∃ w : T.Index, univ.filter (fun p : T.Index => p.1.val + 1 = I.tieCount) = {w}

  phi_mem_of_not_coeffsVanish : I.coeffsVanish = false → I.φ ∈ divisibleValueGroup K

  breadth_eq_add_mul : ∀ p : T.Index, I.tieCount ≤ p.1.val → I.breadth p = I.β p.1 + (p.2.val : ℝ) * I.φ'

  breadth_eq : ∀ p, T.breadthAt F p = ((I.breadth p : ℝ) : EReal)

  baseChart_gap_le : ∀ p, I.breadth p - I.η0 ≤ I.baseChart.radius p

  exponentMargin_pos : 0 < I.exponentMargin
  tau_pos : 0 < I.τ

section Post
variable {I} (H : I.NumericFacts) (hF : F.IsMonomialFrame) (hΓ : divisibleValueGroup K ≠ ⊥) (hT : T.IsBlockTower F)
  (hR0 : I.baseChart.IsTowerChart) {c : TowerChart F T} (hc : c.IsTowerChart)
  (hadm : ∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) (hm : (toPrimitiveRules F I.requirementRules).Meets c)

include H hF hΓ hR0 hc hadm hm in

theorem baseChart_coord_mem_and_lattice_le (hkapGen : I.baseChart.residueField = IntermediateField.adjoin k (Set.range F.residueCoord ∪ (I.residueGenerators : Set Ω))) :
    (∀ p, I.baseChart.normalizedCoord p ∈ c.stageRing T.numBlocks) ∧ I.baseChart.lattice ≤ c.lattice ∧ I.baseChart.residueField ≤ c.residueField :=
  ⟨fun p => chart_ring_mono c (Nat.succ_le_of_lt p.1.2) (I.baseChart_coord_mem_ring_succ hF hc hadm hm hΓ hR0 H.baseChart_gap_le p),
    I.baseChart_lattice_le hF hm hR0, I.baseChart_residueField_le hF hc hm hR0 hkapGen⟩

include hadm in
theorem baseChart_rho_le (p : T.Index) : I.baseChart.radius p ≤ c.radius p := (hadm p.1).2.1 p.2

include H hF hΓ hT hR0 hc hadm hm in

theorem exponentShiftBelow_nonneg_le (hL13 : ChartLatticeComparison K F)
    (hkapGen : I.baseChart.residueField = IntermediateField.adjoin k (Set.range F.residueCoord ∪ (I.residueGenerators : Set Ω))) (l : ℕ) :
    0 ≤ I.exponentShiftBelow c.dataPairs l ∧ I.exponentShiftBelow c.dataPairs l ≤ I.η0 := by
  obtain ⟨h1, h2, h3⟩ := I.baseChart_coord_mem_and_lattice_le H hF hΓ hR0 hc hadm hm hkapGen
  have hthick : T.IsThick F := fun p => by rw [H.breadth_eq p]; exact EReal.coe_ne_top _
  have hL := (hL13 T hT hthick I.baseChart c hR0 hc h1 h2 h3).2.2.1
  rw [H.baseChart_eta] at hL
  have htot := EReal.coe_le_coe_iff.1 hL
  have hnn : ∀ p, 0 ≤ dataExponent c.dataPairs p - I.baseChart.radius p := fun p => sub_nonneg.2 (baseChart_rho_le hadm p)
  refine ⟨Finset.sum_nonneg fun p _ => hnn p, le_trans ?_ htot⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => hnn p

include H hc hadm in

theorem rescalingExponent_eq_of_coeffsVanish (hB : I.coeffsVanish = true) {w : T.Index} (hw : w.1.val + 1 = I.tieCount) :
    I.rescalingExponent c.dataPairs = I.φ + (I.breadth w - c.radius w) ∧ 0 < I.breadth w - c.radius w ∧
      I.breadth w - c.radius w < I.tieGapBound c.dataPairs := by
  obtain ⟨w', hw'⟩ := H.tie_block_singleton hB
  have hww : w = w' := by
    have : w ∈ univ.filter (fun p : T.Index => p.1.val + 1 = I.tieCount) := by simp [hw]
    rw [hw'] at this; simpa using this
  subst hww
  refine ⟨?_, sub_pos.2 (I.chart_rho_lt_breadth hc H.breadth_eq w), (hadm w.1).2.2.2 hw hB w.2⟩
  simp only [rescalingExponent, hB, if_true, tieGap, hw', Finset.sum_singleton, gap, dataExponent, TowerChart.dataPairs]

theorem tieGapBound_le (d : T.Index → Ω × ℝ) : I.tieGapBound d ≤ Min.min I.exponentMargin (I.τ / 4) := by
  unfold tieGapBound; split_ifs
  · exact min_le_right _ _
  · exact le_rfl

include H hF hc hadm hm in

theorem rescalingExponent_spec : I.rescalingExponent c.dataPairs ∈ divisibleValueGroup K ∧ I.rescalingExponent c.dataPairs ∈ c.lattice ∧ I.φ ≤ I.rescalingExponent c.dataPairs ∧
    I.rescalingExponent c.dataPairs < I.φ + I.exponentMargin ∧ I.rescalingExponent c.dataPairs - I.φ < I.τ / 4 ∧
    (I.coeffsVanish = false → I.rescalingExponent c.dataPairs = I.φ) := by
  have hΓ' : I.rescalingExponent c.dataPairs ∈ divisibleValueGroup K := by
    cases hB : I.coeffsVanish
    · simp only [rescalingExponent, hB, Bool.false_eq_true, if_false]; exact H.phi_mem_of_not_coeffsVanish hB
    · obtain ⟨w, hw'⟩ := H.tie_block_singleton hB
      have hw : w.1.val + 1 = I.tieCount := by
        have : w ∈ univ.filter (fun p : T.Index => p.1.val + 1 = I.tieCount) := by rw [hw']; simp
        simpa using this
      rw [(rescalingExponent_eq_of_coeffsVanish H hc hadm hB hw).1, H.tie_breadth_eq w hw]
      have e : I.φ + (-I.φ' - c.radius w) = addValReal I.splitFactor - c.radius w := by linarith [H.splitFactor_val_add]
      rw [e]
      exact (divisibleValueGroup K).sub_mem H.splitFactor_val_mem (hc.isBlockData w.1 w.2).2.1
  refine ⟨hΓ', I.mem_chartLattice_of_exponentInLattice_mem_baseItems hF hm (I.rescalingExponent_mem_baseItems _) hΓ', ?_⟩
  have hτ := H.tau_pos
  have he0 := H.exponentMargin_pos
  cases hB : I.coeffsVanish
  · simp only [rescalingExponent, hB, Bool.false_eq_true, if_false]
    exact ⟨le_rfl, by linarith, by linarith, fun _ => trivial⟩
  · obtain ⟨w, hw'⟩ := H.tie_block_singleton hB
    have hw : w.1.val + 1 = I.tieCount := by
      have : w ∈ univ.filter (fun p : T.Index => p.1.val + 1 = I.tieCount) := by rw [hw']; simp
      simpa using this
    obtain ⟨e, h1, h2⟩ := rescalingExponent_eq_of_coeffsVanish H hc hadm hB hw
    have h3 := I.tieGapBound_le c.dataPairs
    have h4 := min_le_left I.exponentMargin (I.τ / 4)
    have h5 := min_le_right I.exponentMargin (I.τ / 4)
    rw [e]
    exact ⟨by linarith, by linarith, by linarith, fun h => absurd h (by simp)⟩

include hadm in

theorem gap_sub_pos_of_consecutive (hB : I.coeffsVanish = true) {p p' : T.Index} (h : I.Consecutive p p') :
    0 < I.gap c.dataPairs p - I.gap c.dataPairs p' := by
  obtain ⟨hy, hbb, htt⟩ := h
  obtain ⟨b, t⟩ := p
  obtain ⟨b', t'⟩ := p'
  simp only at hbb htt hy
  subst hbb
  have := (hadm b).2.2.1 hy
  rw [if_pos hB] at this
  have := this t t' htt
  simp only [gap, dataExponent, TowerChart.dataPairs]
  exact sub_pos.2 this

include H hadm in

theorem minGapDifference_spec (hB : I.coeffsVanish = true)
    (hGval : ∀ p : T.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs ≠ 0 → I.φ' < addValReal (I.constantPartFn p c.dataPairs)) :
    0 < I.minGapDifference c.dataPairs ∧ I.minGapDifference c.dataPairs ≤ I.μ / 2 ∧ ∀ x ∈ I.gapDifferences c.dataPairs, I.minGapDifference c.dataPairs ≤ x := by
  classical
  refine halfMinOver_spec I.μ _ H.mu_pos ?_
  intro x hx
  simp only [gapDifferences, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and] at hx
  rcases hx with ⟨pp, hpp, rfl⟩ | ⟨p, ⟨hp, hG0⟩, rfl⟩
  · exact gap_sub_pos_of_consecutive hadm hB hpp
  · exact sub_pos.2 (hGval p hp hG0)

include H hF hc hadm in

theorem rescalingExponent_sub_phi_bounds (hGval : ∀ p : T.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs ≠ 0 → I.φ' < addValReal (I.constantPartFn p c.dataPairs)) :
    I.rescaledSplitOrder c.dataPairs - I.φ' = I.rescalingExponent c.dataPairs - I.φ ∧ 0 ≤ I.rescalingExponent c.dataPairs - I.φ ∧
      I.rescalingExponent c.dataPairs - I.φ < I.μ / 2 ∧
      (I.coeffsVanish = true → I.rescalingExponent c.dataPairs - I.φ < I.minGapDifference c.dataPairs) := by
  have e : I.rescaledSplitOrder c.dataPairs - I.φ' = I.rescalingExponent c.dataPairs - I.φ := by
    simp only [rescaledSplitOrder]; linarith [H.splitFactor_val_add]
  refine ⟨e, ?_⟩
  cases hB : I.coeffsVanish
  · simp only [rescalingExponent, hB, Bool.false_eq_true, if_false, sub_self]
    exact ⟨le_rfl, by linarith [H.mu_pos], fun h => absurd h (by simp)⟩
  · obtain ⟨w, hw'⟩ := H.tie_block_singleton hB
    have hw : w.1.val + 1 = I.tieCount := by
      have : w ∈ univ.filter (fun p : T.Index => p.1.val + 1 = I.tieCount) := by rw [hw']; simp
      simpa using this
    obtain ⟨eγ, h1, h2⟩ := rescalingExponent_eq_of_coeffsVanish H hc hadm hB hw
    obtain ⟨m1, m2, -⟩ := minGapDifference_spec H hadm hB hGval
    have hwb : I.tieGapBound c.dataPairs ≤ I.minGapDifference c.dataPairs := by
      unfold tieGapBound; rw [if_pos m1]; exact min_le_left _ _
    rw [eγ]
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩

end Post

end RuleIngredients

end Foliation.Curves.Local.ThickTowers
