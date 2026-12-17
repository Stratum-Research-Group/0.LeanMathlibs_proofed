import Foliation.AllRanks.Local.TerminalTower.SplittingStepLemmas
import Foliation.Curves.Local.ThickTowers.FinalChartProperties

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers Finset

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem emptyRules_isAdmissible (T : BlockTower Ω) : (RequirementRules.empty T).IsAdmissible F :=
  ⟨fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => by simp [RequirementRules.empty], fun _ _ e he => by simp [RequirementRules.empty] at he,
    fun _ _ e he => by simp [RequirementRules.empty] at he, fun _ _ => by simp [RequirementRules.empty]⟩

def unionRules : (n : ℕ) → (Fin n → RequirementRules T) → RequirementRules T
  | 0, _ => RequirementRules.empty T
  | n + 1, Q => (Q 0).union (unionRules n (fun j => Q j.succ))

theorem unionRules_isAdmissible : ∀ (n : ℕ) (Q : Fin n → RequirementRules T), (∀ j, (Q j).IsAdmissible F) →
    (unionRules n Q).IsAdmissible F
  | 0, _, _ => emptyRules_isAdmissible T
  | n + 1, Q, hQ => isAdmissible_union (hQ 0) (unionRules_isAdmissible n _ fun j => hQ j.succ)

theorem meets_of_unionRules_meets {c : TowerChart F T} : ∀ (n : ℕ) (Q : Fin n → RequirementRules T), (unionRules n Q).Meets c →
    ∀ j, (Q j).Meets c
  | 0, _, _, j => j.elim0
  | n + 1, Q, hm, j => by
    obtain ⟨h0, hs⟩ := meets_and_of_meets_union hm
    refine Fin.cases h0 (fun j' => ?_) j
    exact meets_of_unionRules_meets n (fun j => Q j.succ) hs j'

theorem withDataExponent_const (Q0 : RequirementRules T) (γf : (T.Index → Ω × ℝ) → ℝ) (γ₀ : ℝ) :
    withDataExponent (fun _ => Q0) γf γ₀ = Q0 := by
  cases Q0
  simp only [withDataExponent]
  congr <;> funext j d <;> split_ifs with h <;> simp [h]

def unionIngredients (R0 : TowerChart F T) (S : Finset Ω) : RuleIngredients F T where
  tieCount := 0
  baseChart := R0
  η0 := R0.totalGap.toReal
  φ := 0
  φ' := 0
  τ := 1
  μ := 1
  exponentMargin := 1
  coeffsVanish := false
  breadth p := (T.breadthAt F p).toReal
  β b := if h : 0 < T.blockLen b then (T.breadthAt F ⟨b, ⟨0, h⟩⟩).toReal else 0
  remainderExponent _ := 0
  remainderDeriv _ _ := 0
  remainder _ := 0
  coordDeriv _ := 0
  remainderPoleBound _ := 0
  coordDerivPoleBound _ := 0
  centrePoleBound _ := 0
  splitFactor := 1
  lowPartExponent := 0
  lowPartCoeff _ := 0
  constants := ∅
  residueGenerators := S
  constantPartFn _ _ := 0

theorem existsChartMeetingRules (K : IntermediateField k Ω) (F : MonomialFrame K) : ExistsChartMeetingRules K F := by
  intro hStd T hT hB1 R0 hR0 n Q hQ
  have hF : F.IsMonomialFrame := hStd.2
  have hΓ : divisibleValueGroup K ≠ ⊥ := divisibleValueGroup_ne_bot_of_isStandardSetup hStd.1
  have hOC := (chartFacts_of_std K F hStd).exists_chart_meeting_requirements
  obtain ⟨S, hS⟩ := hR0.isBaseChart.residueField_fg
  set I := unionIngredients R0 S with hI
  have hbR : ∀ p, T.breadthAt F p = ((I.breadth p : ℝ) : EReal) := fun p =>
    (EReal.coe_toReal (hT.2.1 p) (br_ne_bot_at_zero _ _)).symm
  have hIB1 : ∀ p : T.Index, I.tieCount ≤ p.1.val → I.breadth p = I.β p.1 + (p.2.val : ℝ) * I.φ' := by
    intro p _
    have h : 0 < T.blockLen p.1 := lt_of_le_of_lt (Nat.zero_le _) p.2.2
    show (T.breadthAt F p).toReal = (if h : 0 < T.blockLen p.1 then (T.breadthAt F ⟨p.1, ⟨0, h⟩⟩).toReal else 0) + (p.2.val : ℝ) * 0
    rw [dif_pos h, mul_zero, add_zero, hB1 p.1 p.2 ⟨0, h⟩]
  have hG : ∀ p : T.Index, DependsOnlyAbove p.1.val (I.constantPartFn p) := fun _ _ _ _ => rfl
  obtain ⟨c, hc, hadm, hmeet⟩ := I.exists_chart_meets_ruleFamily hΓ hOC hT.1 hR0 hbR hG hIB1
    (fun _ => (divisibleValueGroup K).zero_mem) one_pos one_pos (fun _ => unionRules n Q)
    (fun _ => unionRules_isAdmissible n Q hQ)
  obtain ⟨hm, hmQ⟩ := meets_and_of_meets_union hmeet
  rw [withDataExponent_const] at hmQ

  have hη := eta_eq_coe_toReal_of_thick hT.2.1 R0
  obtain ⟨-, hgap⟩ := gap_le_eta hStd hT R0 hR0 hη
  have hgap0 : ∀ p, I.breadth p - I.η0 ≤ I.baseChart.radius p := by
    intro p
    have := (hgap p).1
    rw [hbR p, ← EReal.coe_sub, EReal.coe_le_coe_iff] at this
    exact this
  refine ⟨c, hc, fun b => ?_, meets_of_unionRules_meets n Q hmQ, I.baseChart_lattice_le hF hm hR0, I.baseChart_residueField_le hF hc hm hR0 hS,
    fun p => chart_ring_mono c (Nat.succ_le_of_lt p.1.2) (I.baseChart_coord_mem_ring_succ hF hc hadm hm hΓ hR0 hgap0 p)⟩
  obtain ⟨h1, h2, h3, -⟩ := hadm b
  refine ⟨h1, h2, fun t t' => ?_⟩
  have := h3 (Nat.zero_le _)
  simp only [I, unionIngredients, Bool.false_eq_true, if_false, mul_zero, sub_zero] at this
  exact this t t'

end

end Foliation.AllRanks.Local.TerminalTower
