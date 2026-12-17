import Foliation.Curves.Local.ThickTowers.AdmissibilityRulesValid
import Foliation.Curves.Local.Derivations.NegLogNormBasic

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem subset_henselizationIn {C : Set Ω} : C ⊆ (henselizationIn k C : Set Ω) := fun x hx =>
  (Algebra.mem_sInf).2 fun _ hH => hH.1 hx

theorem chart_ring_le_succ (c : TowerChart F T) (j : ℕ) : c.stageRing j ≤ c.stageRing (j + 1) := by
  intro x hx
  rw [TowerChart.stageRing.eq_2]
  split_ifs with h
  · exact subset_henselizationIn (Or.inl hx)
  · exact hx

theorem chart_ring_mono (c : TowerChart F T) {j j' : ℕ} (h : j ≤ j') : c.stageRing j ≤ c.stageRing j' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (chart_ring_le_succ c _)

theorem chart_coord_mem_ring_succ (c : TowerChart F T) (p : T.Index) : c.normalizedCoord p ∈ c.stageRing (p.1.val + 1) := by
  rw [TowerChart.stageRing.eq_2, dif_pos p.1.2]
  exact subset_henselizationIn (Or.inr ⟨p.2, rfl⟩)

namespace RuleIngredients
variable (I : RuleIngredients F T)

theorem mem_chartRequirementRules_zero_of_mem_baseItems {d : T.Index → Ω × ℝ} {it : ChartRequirement Ω} (h : it ∈ I.baseItems d) : it ∈ I.requirementRules 0 d := by
  unfold requirementRules; rw [if_pos rfl]; exact List.mem_append_right _ h

theorem mem_chartRequirementRules_of_mem_indexItems {d : T.Index → Ω × ℝ} {it : ChartRequirement Ω} {j : ℕ} (p : T.Index) (hp : p.1.val = j)
    (h : it ∈ I.indexItems d p) : it ∈ I.requirementRules j d := by
  unfold requirementRules
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨p, mem_indexList p, by rw [if_pos hp]; exact h⟩)))

theorem mem_chartRequirementRules_of_mem_evaluationItems {d : T.Index → Ω × ℝ} {it : ChartRequirement Ω} {j : ℕ} (h : it ∈ I.evaluationItems j d) :
    it ∈ I.requirementRules j d := by
  unfold requirementRules
  exact List.mem_append_left _ (List.mem_append_right _ h)

theorem mem_chartRequirementRules_top_of_mem_topLevelItems {d : T.Index → Ω × ℝ} {it : ChartRequirement Ω} (h : it ∈ I.topLevelItems) :
    it ∈ I.requirementRules T.numBlocks d := by
  unfold requirementRules
  rw [if_pos rfl]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem mem_baseItems_of_mem_baseStaticItems {d : T.Index → Ω × ℝ} {it : ChartRequirement Ω} (h : it ∈ I.baseStaticItems) : it ∈ I.baseItems d := by
  unfold baseItems
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem rescalingExponent_mem_baseItems (d : T.Index → Ω × ℝ) : ChartRequirement.exponentInLattice (I.rescalingExponent d) ∈ I.baseItems d := by
  unfold baseItems
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))

theorem mem_baseItems_of_mem_baseTruncationItems {d : T.Index → Ω × ℝ} {it : ChartRequirement Ω} {l : ℕ} (hl : l ≤ T.numBlocks) (h : it ∈ I.baseTruncationItems d l) :
    it ∈ I.baseItems d := by
  unfold baseItems
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨l, List.mem_range.2 (by omega), h⟩))

theorem mem_baseItems_of_mem_baseIndexItems {d : T.Index → Ω × ℝ} {it : ChartRequirement Ω} (p : T.Index) (h : it ∈ I.baseIndexItems d p) :
    it ∈ I.baseItems d := by
  unfold baseItems
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨p, mem_indexList p, h⟩)

theorem mem_baseIndexItems_of_mem_baseCoordItems {d : T.Index → Ω × ℝ} {it : ChartRequirement Ω} {p : T.Index} (hp : I.tieCount ≤ p.1.val)
    (h : it ∈ I.baseCoordItems d p) : it ∈ I.baseIndexItems d p := by
  unfold baseIndexItems
  exact List.mem_append_left _ (List.mem_append_right _ (by rw [if_pos hp]; exact h))

section Post
variable (hF : F.IsMonomialFrame) {c : TowerChart F T} (hc : c.IsTowerChart)
  (hadm : ∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) (hm : (toPrimitiveRules F I.requirementRules).Meets c)

include hF hm in

theorem xpow_mem_normLtOneInSubalgebra_of_positiveExponent_mem_baseItems {e : ℝ} (hit : ChartRequirement.positiveExponent e ∈ I.baseItems c.dataPairs) (he : e ∈ divisibleValueGroup K) (hpos : 0 < e) :
    F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0) :=
  holdsIn_of_meets_toPrimitiveRules hF I.requirementRules c hm (Nat.zero_le _) (I.mem_chartRequirementRules_zero_of_mem_baseItems hit) ⟨he, hpos⟩

include hF hm in

theorem mem_chartLattice_of_exponentInLattice_mem_baseItems {e : ℝ} (hit : ChartRequirement.exponentInLattice e ∈ I.baseItems c.dataPairs) (he : e ∈ divisibleValueGroup K) : e ∈ c.lattice :=
  holdsIn_of_meets_toPrimitiveRules hF I.requirementRules c hm (Nat.zero_le _) (I.mem_chartRequirementRules_zero_of_mem_baseItems hit) he

include hF hm in

theorem baseChart_lattice_le (hR0 : I.baseChart.IsTowerChart) : I.baseChart.lattice ≤ c.lattice := by
  apply (AddSubgroup.closure_le _).2
  rintro _ ⟨l, rfl⟩
  refine I.mem_chartLattice_of_exponentInLattice_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseStaticItems ?_) (hR0.isBaseChart.exponent_mem l)
  unfold baseStaticItems
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map.2 ⟨l, Finset.mem_toList.2 (Finset.mem_univ l), rfl⟩))))

include hF hm hc in

theorem baseChart_residueField_le (hR0 : I.baseChart.IsTowerChart)
    (hkapGen : I.baseChart.residueField = IntermediateField.adjoin k (Set.range F.residueCoord ∪ (I.residueGenerators : Set Ω))) :
    I.baseChart.residueField ≤ c.residueField := by
  rw [hkapGen]
  apply IntermediateField.adjoin_le_iff.2
  rintro z (⟨j, rfl⟩ | hz)
  · obtain ⟨S, hS⟩ := hc.isBaseChart.residueField_fg
    show F.residueCoord j ∈ c.residueField
    rw [hS]
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
  · have hit : ChartRequirement.residueConstant z ∈ I.baseItems c.dataPairs := by
      refine I.mem_baseItems_of_mem_baseStaticItems ?_
      unfold baseStaticItems
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.2 ⟨z, Finset.mem_toList.2 hz, rfl⟩))))
    have hok : z ∈ residueCoordAlgClosure F := hR0.isBaseChart.residueField_le (by
      rw [hkapGen]; exact IntermediateField.subset_adjoin _ _ (Or.inr hz))
    exact holdsIn_of_meets_toPrimitiveRules hF I.requirementRules c hm (Nat.zero_le _) (I.mem_chartRequirementRules_zero_of_mem_baseItems hit) hok

include hc hadm in

theorem centreDivisibilityExponentLowerBound_lt_nu (hR0 : I.baseChart.IsTowerChart) (hgap0 : ∀ p, I.breadth p - I.η0 ≤ I.baseChart.radius p) (p : T.Index) :
    ((I.centreDivisibilityExponentLowerBound p : ℝ) : EReal) < addVal (I.centreOffset c.dataPairs p) := by
  have hlo : I.centreDivisibilityExponentLowerBound p = I.baseChart.radius p := max_eq_right (hgap0 p)
  rw [hlo]
  have h1 : ((I.baseChart.radius p : ℝ) : EReal) < addVal (T.elemAt p - I.baseChart.center p) := (hR0.isBlockData p.1 p.2).2.2
  have h2 : ((c.radius p : ℝ) : EReal) < addVal (T.elemAt p - c.center p) := (hc.isBlockData p.1 p.2).2.2
  have h3 : I.baseChart.radius p ≤ c.radius p := (hadm p.1).2.1 p.2
  have e : I.centreOffset c.dataPairs p = (T.elemAt p - I.baseChart.center p) + -(T.elemAt p - c.center p) := by
    simp only [centreOffset, TowerChart.dataPairs]; ring
  rw [e]
  refine lt_of_lt_of_le (lt_min h1 ?_) (min_le_nu_add' _ _)
  rw [Derivations.nu_neg']
  exact lt_of_le_of_lt (EReal.coe_le_coe_iff.2 h3) h2

include hc hadm in

theorem centreDivisibilityExponent_spec (hΓ : divisibleValueGroup K ≠ ⊥) (hR0 : I.baseChart.IsTowerChart) (hgap0 : ∀ p, I.breadth p - I.η0 ≤ I.baseChart.radius p)
    (p : T.Index) : I.centreDivisibilityExponent c.dataPairs p ∈ divisibleValueGroup K ∧ I.centreDivisibilityExponentLowerBound p < I.centreDivisibilityExponent c.dataPairs p ∧
      ((I.centreDivisibilityExponent c.dataPairs p : ℝ) : EReal) ≤ addVal (I.centreOffset c.dataPairs p) := by
  have hlt := I.centreDivisibilityExponentLowerBound_lt_nu hc hadm hR0 hgap0 p
  have hex : ∃ N' : ℝ, N' ∈ divisibleValueGroup K ∧ I.centreDivisibilityExponentLowerBound p < N' ∧ ((N' : ℝ) : EReal) ≤ addVal (I.centreOffset c.dataPairs p) := by
    by_cases h0 : I.centreOffset c.dataPairs p = 0
    · obtain ⟨N', hN', h1, -⟩ := exists_mem_between_of_ne_bot (divisibleValueGroup K) hΓ
        (show I.centreDivisibilityExponentLowerBound p < I.centreDivisibilityExponentLowerBound p + 1 by linarith)
      exact ⟨N', hN', h1, by rw [h0, nu_zero']; exact le_top⟩
    · rw [nu_of_ne h0] at hlt ⊢
      obtain ⟨N', hN', h1, h2⟩ := exists_mem_Ioc_of_ne_bot (divisibleValueGroup K) hΓ
        (EReal.coe_lt_coe_iff.1 hlt)
      exact ⟨N', hN', h1, EReal.coe_le_coe_iff.2 h2⟩
  unfold centreDivisibilityExponent
  rw [dif_pos hex]
  exact hex.choose_spec

include hF hc hadm hm in

theorem baseChart_coord_mem_ring_succ (hΓ : divisibleValueGroup K ≠ ⊥) (hR0 : I.baseChart.IsTowerChart) (hgap0 : ∀ p, I.breadth p - I.η0 ≤ I.baseChart.radius p)
    (p : T.Index) : I.baseChart.normalizedCoord p ∈ c.stageRing (p.1.val + 1) := by
  obtain ⟨hN'Γ, hlo, hle⟩ := I.centreDivisibilityExponent_spec hc hadm hΓ hR0 hgap0 p
  set N' := I.centreDivisibilityExponent c.dataPairs p with hN'
  set a := I.centreOffset c.dataPairs p with ha
  have hρ0Γ : I.baseChart.radius p ∈ divisibleValueGroup K := (hR0.isBlockData p.1 p.2).2.1
  have hρΓ : c.radius p ∈ divisibleValueGroup K := (hc.isBlockData p.1 p.2).2.1
  have hρ0ρ : I.baseChart.radius p ≤ c.radius p := (hadm p.1).2.1 p.2
  have hlo0 : I.baseChart.radius p ≤ I.centreDivisibilityExponentLowerBound p := le_max_right _ _

  have haL : a ∈ T.stageField F p.1 := sub_mem (hc.isBlockData p.1 p.2).1 (hR0.isBlockData p.1 p.2).1
  have hxL : F.valuePow (-N') ∈ T.stageField F p.1 :=
    BlockTower.L_mono T F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF ((divisibleValueGroup K).neg_mem hN'Γ))
  have hnorm : ‖F.valuePow (-N') * a‖ ≤ 1 := by
    rw [norm_mul, Derivations.norm_xpow hF ((divisibleValueGroup K).neg_mem hN'Γ), neg_neg]
    have := (coe_le_nu_iff' a N').1 hle
    calc Real.exp N' * ‖a‖ ≤ Real.exp N' * Real.exp (-N') :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hit9 : ChartRequirement.memMonomialMul N' a ∈ I.requirementRules p.1.val c.dataPairs :=
    I.mem_chartRequirementRules_of_mem_indexItems p rfl (by unfold indexItems; simp [hN', ha])
  have hs9 : c.MemMonomialMul p.1.val N' a :=
    holdsIn_of_meets_toPrimitiveRules hF I.requirementRules c hm (le_of_lt p.1.2) hit9 ⟨hN'Γ, mul_mem hxL haL, hnorm⟩

  have hp1 : F.valuePow (N' - I.baseChart.radius p) ∈ normLtOneInSubalgebra (c.stageRing 0) := by
    refine I.xpow_mem_normLtOneInSubalgebra_of_positiveExponent_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p ?_) ((divisibleValueGroup K).sub_mem hN'Γ hρ0Γ) (by linarith)
    unfold baseIndexItems; simp [hN']
  have hp2 : F.valuePow (c.radius p - I.baseChart.radius p) ∈ c.stageRing 0 := by
    by_cases he : c.radius p = I.baseChart.radius p
    · rw [he, sub_self, xpow_zero hF]; exact (c.stageRing 0).one_mem
    · refine (I.xpow_mem_normLtOneInSubalgebra_of_positiveExponent_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p ?_) ((divisibleValueGroup K).sub_mem hρΓ hρ0Γ)
        (sub_pos.2 (lt_of_le_of_ne hρ0ρ (Ne.symm he)))).1
      unfold baseIndexItems; simp [dataExponent, TowerChart.dataPairs]

  have hX0 := hF.valuePow_ne_zero _ hρ0Γ
  have hX := hF.valuePow_ne_zero _ hρΓ
  have hY := hF.valuePow_ne_zero _ hN'Γ
  have e : I.baseChart.normalizedCoord p = F.valuePow (N' - I.baseChart.radius p) * (F.valuePow (-N') * a) +
      F.valuePow (c.radius p - I.baseChart.radius p) * c.normalizedCoord p := by
    rw [xpow_sub hF hN'Γ hρ0Γ, xpow_sub hF hρΓ hρ0Γ, xpow_neg hF hN'Γ]
    simp only [TowerChart.normalizedCoord, ha, centreOffset, TowerChart.dataPairs]
    field_simp
    ring
  rw [e]
  refine add_mem (mul_mem (chart_ring_mono c (Nat.zero_le _) hp1.1) (chart_ring_le_succ c _ hs9.2.1))
    (mul_mem (chart_ring_mono c (Nat.zero_le _) hp2) (chart_coord_mem_ring_succ c p))

end Post

end RuleIngredients

end Foliation.Curves.Local.ThickTowers
