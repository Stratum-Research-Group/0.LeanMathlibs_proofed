import Foliation.AllRanks.Local.DenseTowers.TieChainStandingFacts
import Foliation.AllRanks.Local.DenseTowers.BlockConstruction
import Foliation.Curves.Local.ThickTowers.TieChainCyclicTower

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.DenseTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section

variable {T0 : BlockTower Ω} {C : CyclicBlockData Ω} {J : ℕ} {F : MonomialFrame K}

theorem appendBlocks_isTower (hT0 : T0.IsBlockTower F) {φ' : ℝ} (hSB : BlockConditionsUpTo F (T0.stageField F T0.numBlocks) φ' C J) :
    (appendCyclicBlocks T0 C J).IsBlockTower F := by
  intro b
  by_cases h : b.val < T0.numBlocks
  · rw [appendCyclicBlocks_L_of_le T0 C J F b h.le, appendCyclicBlocks_y_eq_of_lt T0 C J b h, isBreadthBlock_comp_finCast]
    exact hT0 ⟨b.val, h⟩
  · obtain ⟨l, hl, e1, e2⟩ := appendCyclicBlocks_exists_eq_add_of_not_lt b h
    rw [appendCyclicBlocks_y_eq_of_not_lt T0 C J b h, isBreadthBlock_comp_finCast, e1, e2, appendCyclicBlocks_L_add T0 C J F _ hl.le]
    exact (hSB _ hl).2.1

theorem appendBlocks_thick (hT0 : T0.IsThick F) {φ' : ℝ} (hSB : BlockConditionsUpTo F (T0.stageField F T0.numBlocks) φ' C J) :
    (appendCyclicBlocks T0 C J).IsThick F := by
  rintro ⟨b, t⟩
  show breadth ((appendCyclicBlocks T0 C J).stageField F b) ((appendCyclicBlocks T0 C J).generator b t) ≠ ⊤
  by_cases h : b.val < T0.numBlocks
  · rw [appendCyclicBlocks_L_of_le T0 C J F b h.le, appendCyclicBlocks_y_of_lt T0 C J b h t]
    exact hT0 ⟨⟨b.val, h⟩, ⟨t.val, _⟩⟩
  · obtain ⟨l, hl, e1, e2⟩ := appendCyclicBlocks_exists_eq_add_of_not_lt b h
    have ht : t.val < C.length l := lt_of_lt_of_eq t.2 (by rw [appendCyclicBlocks_q_of_not_lt T0 C J b h, e1])
    have h1 := (hSB _ hl).2.2.1 ⟨t.val, ht⟩
    dsimp only at h1
    rw [appendCyclicBlocks_y_of_not_lt T0 C J b h t, e1, e2, appendCyclicBlocks_L_add T0 C J F _ hl.le, h1]
    exact EReal.coe_ne_top _

theorem appendBlocks_tie_mem_baseField (hK0 : ∀ p, T0.elemAt p ∈ K) :
    ∀ p : (appendCyclicBlocks T0 C J).Index, p.1.val < T0.numBlocks → (appendCyclicBlocks T0 C J).elemAt p ∈ K := by
  rintro ⟨b, t⟩ h
  show (appendCyclicBlocks T0 C J).generator b t ∈ K
  rw [appendCyclicBlocks_y_of_lt T0 C J b h t]; exact hK0 ⟨⟨b.val, h⟩, ⟨t.val, _⟩⟩

theorem appendBlocks_mem_algClosure (hK0 : ∀ p, T0.elemAt p ∈ K) {φ' : ℝ} (hSB : BlockConditionsUpTo F (T0.stageField F T0.numBlocks) φ' C J) :
    ∀ p, (appendCyclicBlocks T0 C J).elemAt p ∈ algClosureInCompletion K := by
  rintro ⟨b, t⟩
  show (appendCyclicBlocks T0 C J).generator b t ∈ algClosureInCompletion K
  by_cases h : b.val < T0.numBlocks
  · rw [appendCyclicBlocks_y_of_lt T0 C J b h t]; exact Curves.Local.Derivations.le_relAlgClosure K (hK0 ⟨⟨b.val, h⟩, ⟨t.val, _⟩⟩)
  · obtain ⟨l, hl, e1, -⟩ := appendCyclicBlocks_exists_eq_add_of_not_lt b h
    have ht : t.val < C.length l := lt_of_lt_of_eq t.2 (by rw [appendCyclicBlocks_q_of_not_lt T0 C J b h, e1])
    rw [appendCyclicBlocks_y_of_not_lt T0 C J b h t, e1]
    exact (hSB _ hl).1 ⟨t.val, ht⟩

theorem appendBlocks_maxThick (hT0 : T0.IsBlockTower F) (hT0' : T0.IsThick F) {φ' : ℝ}
    (hSB : BlockConditionsUpTo F (T0.stageField F T0.numBlocks) φ' C J) (hinf : ∀ z ∈ K, breadth (C.levelField (T0.stageField F T0.numBlocks) J) z = ⊤) :
    (appendCyclicBlocks T0 C J).IsMaximalThick F := by
  refine ⟨appendBlocks_isTower hT0 hSB, appendBlocks_thick hT0' hSB, fun z hz => ?_⟩
  rw [appendCyclicBlocks_J, appendCyclicBlocks_L_add T0 C J F J le_rfl]
  exact hinf z hz

theorem appendBlocks_breadth_of_high {φ' : ℝ} (hSB : BlockConditionsUpTo F (T0.stageField F T0.numBlocks) φ' C J) (b : Fin (appendCyclicBlocks T0 C J).numBlocks)
    (h : ¬ b.val < T0.numBlocks) (t : Fin ((appendCyclicBlocks T0 C J).blockLen b)) :
    (appendCyclicBlocks T0 C J).breadthAt F ⟨b, t⟩ = ((C.breadth φ' (b.val - T0.numBlocks) t.val : ℝ) : EReal) := by
  have h1 := (hSB _ (appendCyclicBlocks_sub_lt b h)).2.2.1 ⟨t.val, appendCyclicBlocks_lt_cyclicBlockData_q b h t⟩
  dsimp only at h1
  show breadth ((appendCyclicBlocks T0 C J).stageField F b) ((appendCyclicBlocks T0 C J).generator b t) = _
  rw [appendCyclicBlocks_y_of_not_lt T0 C J b h, appendCyclicBlocks_L_of_not_lt b h, h1]

theorem appendBlocks_formValuation_of_high {φ' : ℝ} (hSB : BlockConditionsUpTo F (T0.stageField F T0.numBlocks) φ' C J) (b : Fin (appendCyclicBlocks T0 C J).numBlocks)
    (h : ¬ b.val < T0.numBlocks) :
    (∀ t, differentialVal ((appendCyclicBlocks T0 C J).stageField F b) (boundedDifferential ((appendCyclicBlocks T0 C J).stageField F b) ((appendCyclicBlocks T0 C J).generator b t)) =
      (appendCyclicBlocks T0 C J).breadthAt F ⟨b, t⟩) ∧
    ∀ hh : Fin ((appendCyclicBlocks T0 C J).blockLen b) → Ω,
      differentialVal ((appendCyclicBlocks T0 C J).stageField F b) (∑ t, hh t • boundedDifferential ((appendCyclicBlocks T0 C J).stageField F b) ((appendCyclicBlocks T0 C J).generator b t)) =
                     ⨅ t, (addVal (hh t) + differentialVal ((appendCyclicBlocks T0 C J).stageField F b) (boundedDifferential ((appendCyclicBlocks T0 C J).stageField F b) ((appendCyclicBlocks T0 C J).generator b t))) := by
  have hq := appendCyclicBlocks_q_of_not_lt T0 C J b h
  have hb := appendBlocks_breadth_of_high hSB b h
  rw [appendCyclicBlocks_L_of_not_lt b h]
  obtain ⟨-, -, -, hOr, hv, -⟩ := hSB _ (appendCyclicBlocks_sub_lt b h)
  refine ⟨fun t => ?_, ?_⟩
  · rw [hb t, appendCyclicBlocks_y_of_not_lt T0 C J b h]
    exact hv ⟨t.val, appendCyclicBlocks_lt_cyclicBlockData_q b h t⟩
  · have e : (fun t : Fin ((appendCyclicBlocks T0 C J).blockLen b) =>
        boundedDifferential (C.levelField (T0.stageField F T0.numBlocks) (b.val - T0.numBlocks)) ((appendCyclicBlocks T0 C J).generator b t)) =
        fun t => (fun s : Fin (C.length (b.val - T0.numBlocks)) =>
          boundedDifferential (C.levelField (T0.stageField F T0.numBlocks) (b.val - T0.numBlocks)) (C.elem (b.val - T0.numBlocks) s)) (Fin.cast hq t) :=
      funext fun t => by rw [appendCyclicBlocks_y_of_not_lt T0 C J b h]; rfl
    have hO' : IsValuationOrthogonal (C.levelField (T0.stageField F T0.numBlocks) (b.val - T0.numBlocks)) (fun t : Fin ((appendCyclicBlocks T0 C J).blockLen b) =>
        boundedDifferential (C.levelField (T0.stageField F T0.numBlocks) (b.val - T0.numBlocks)) ((appendCyclicBlocks T0 C J).generator b t)) := by
      rw [e]
      exact (orth_comp_finCast hq (fun s : Fin (C.length (b.val - T0.numBlocks)) =>
          boundedDifferential (C.levelField (T0.stageField F T0.numBlocks) (b.val - T0.numBlocks)) (C.elem (b.val - T0.numBlocks) s))).mpr hOr
    exact hO'

theorem appendBlocks_blockConst_mem_of_high {φ' : ℝ} (hSB : BlockConditionsUpTo F (T0.stageField F T0.numBlocks) φ' C J) (b : Fin (appendCyclicBlocks T0 C J).numBlocks)
    (h : ¬ b.val < T0.numBlocks) (t : Fin ((appendCyclicBlocks T0 C J).blockLen b)) :
    C.coeff (b.val - T0.numBlocks) t.val ∈ residueCoordAlgClosure F ∧
      (C.coeff (b.val - T0.numBlocks) t.val ≠ 0 → (((appendCyclicBlocks T0 C J).blockLen b : ℝ) - (t.val : ℝ)) * φ' ∈ divisibleValueGroup K) := by
  have hqR : (((appendCyclicBlocks T0 C J).blockLen b : ℕ) : ℝ) = ((C.length (b.val - T0.numBlocks) : ℕ) : ℝ) := by
    rw [appendCyclicBlocks_q_of_not_lt T0 C J b h]
  have h3 := (hSB _ (appendCyclicBlocks_sub_lt b h)).2.2.2.2.2.1 ⟨t.val, appendCyclicBlocks_lt_cyclicBlockData_q b h t⟩
  dsimp only at h3
  rw [hqR]; exact h3

theorem appendBlocks_lieEstimate {φ' : ℝ} (E : Derivation k Ω Ω) (hSB : BlockConditionsUpTo F (T0.stageField F T0.numBlocks) φ' C J)
    (hSH : CyclicLieEstimate F (T0.stageField F T0.numBlocks) E φ' C C.μ C.ε J) :
    ∀ p : (appendCyclicBlocks T0 C J).Index, T0.numBlocks ≤ p.1.val → ∀ ω : BoundedDifferentials (T0.stageField F T0.numBlocks),
      ω - boundedDifferential (T0.stageField F T0.numBlocks) ((appendCyclicBlocks T0 C J).elemAt p) ∈ spanDifferentials (T0.stageField F T0.numBlocks) ((appendCyclicBlocks T0 C J).stageField F p.1) →
      (appendCyclicBlocks T0 C J).breadthAt F p - ((C.ε (p.1.val - T0.numBlocks) : ℝ) : EReal) < differentialVal (T0.stageField F T0.numBlocks) ω →
      (appendCyclicBlocks T0 C J).breadthAt F p + ((φ' + C.μ (p.1.val - T0.numBlocks) : ℝ) : EReal) ≤
        differentialVal ((appendCyclicBlocks T0 C J).stageField F p.1) (restrictForm (T0.stageField F T0.numBlocks) ((appendCyclicBlocks T0 C J).stageField F p.1)
                       (lieDerivative (T0.stageField F T0.numBlocks) E ω) -
                       boundedDifferential ((appendCyclicBlocks T0 C J).stageField F p.1) (nextTowerElem F (appendCyclicBlocks T0 C J) (fun p => C.coeff (p.1.val - T0.numBlocks) p.2.val) φ' p)) := by
  rintro ⟨b, t⟩ hb ω h1 h2
  have h : ¬ b.val < T0.numBlocks := by simp at hb; omega
  have hyy : (appendCyclicBlocks T0 C J).elemAt ⟨b, t⟩ = C.elem (b.val - T0.numBlocks) t.val := appendCyclicBlocks_y_of_not_lt T0 C J b h t
  dsimp only at h1 h2 ⊢
  rw [hyy, appendCyclicBlocks_L_of_not_lt b h] at h1
  rw [appendBlocks_breadth_of_high hSB b h t] at h2 ⊢
  rw [appendCyclicBlocks_L_of_not_lt b h, appendCyclicBlocks_nextTowerElem φ' b h t]
  have h2' : ((C.breadth φ' (b.val - T0.numBlocks) t.val - C.ε (b.val - T0.numBlocks) : ℝ) : EReal) < differentialVal (T0.stageField F T0.numBlocks) ω := by
    rw [EReal.coe_sub]; exact h2
  have key := hSH _ (appendCyclicBlocks_sub_lt b h) t.val (appendCyclicBlocks_lt_cyclicBlockData_q b h t) ω h1 h2'
  rw [← EReal.coe_add, ← add_assoc]; exact key

end

end

end Foliation.AllRanks.Local.DenseTowers
