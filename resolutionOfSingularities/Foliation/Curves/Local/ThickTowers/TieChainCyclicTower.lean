import Foliation.Curves.Local.ThickTowers.FixedSplittingStandingFacts
import Foliation.Curves.Local.ThickTowers.CyclicBlockConstruction

open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.Curves.Local.ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section

def appendCyclicBlocks (T0 : BlockTower Ω) (C : CyclicBlockData Ω) (J : ℕ) : BlockTower Ω where
  numBlocks := T0.numBlocks + J
  blockLen b := if h : b.val < T0.numBlocks then T0.blockLen ⟨b.val, h⟩ else C.length (b.val - T0.numBlocks)
  generator b t := if h : b.val < T0.numBlocks then
              T0.generator ⟨b.val, h⟩ ⟨t.val, lt_of_lt_of_eq t.2 (dif_pos h)⟩
            else C.elem (b.val - T0.numBlocks) t.val

variable (T0 : BlockTower Ω) (C : CyclicBlockData Ω) (J : ℕ)

theorem appendCyclicBlocks_J : (appendCyclicBlocks T0 C J).numBlocks = T0.numBlocks + J := rfl

theorem appendCyclicBlocks_q_of_lt (b : Fin (appendCyclicBlocks T0 C J).numBlocks) (h : b.val < T0.numBlocks) :
    (appendCyclicBlocks T0 C J).blockLen b = T0.blockLen ⟨b.val, h⟩ := dif_pos h

theorem appendCyclicBlocks_q_of_not_lt (b : Fin (appendCyclicBlocks T0 C J).numBlocks) (h : ¬ b.val < T0.numBlocks) :
    (appendCyclicBlocks T0 C J).blockLen b = C.length (b.val - T0.numBlocks) := dif_neg h

theorem appendCyclicBlocks_y_of_lt (b : Fin (appendCyclicBlocks T0 C J).numBlocks) (h : b.val < T0.numBlocks) (t : Fin ((appendCyclicBlocks T0 C J).blockLen b)) :
    (appendCyclicBlocks T0 C J).generator b t = T0.generator ⟨b.val, h⟩ ⟨t.val, lt_of_lt_of_eq t.2 (appendCyclicBlocks_q_of_lt T0 C J b h)⟩ :=
  dif_pos h

theorem appendCyclicBlocks_y_of_not_lt (b : Fin (appendCyclicBlocks T0 C J).numBlocks) (h : ¬ b.val < T0.numBlocks) (t : Fin ((appendCyclicBlocks T0 C J).blockLen b)) :
    (appendCyclicBlocks T0 C J).generator b t = C.elem (b.val - T0.numBlocks) t.val :=
  dif_neg h

theorem appendCyclicBlocks_y_eq_of_lt (b : Fin (appendCyclicBlocks T0 C J).numBlocks) (h : b.val < T0.numBlocks) :
    (appendCyclicBlocks T0 C J).generator b = fun t => T0.generator ⟨b.val, h⟩ (Fin.cast (appendCyclicBlocks_q_of_lt T0 C J b h) t) :=
  funext fun t => appendCyclicBlocks_y_of_lt T0 C J b h t

theorem appendCyclicBlocks_y_eq_of_not_lt (b : Fin (appendCyclicBlocks T0 C J).numBlocks) (h : ¬ b.val < T0.numBlocks) :
    (appendCyclicBlocks T0 C J).generator b = fun t => C.block (b.val - T0.numBlocks) (Fin.cast (appendCyclicBlocks_q_of_not_lt T0 C J b h) t) :=
  funext fun t => appendCyclicBlocks_y_of_not_lt T0 C J b h t

variable (F : MonomialFrame K)

theorem appendCyclicBlocks_L_of_le : ∀ m ≤ T0.numBlocks, (appendCyclicBlocks T0 C J).stageField F m = T0.stageField F m
  | 0, _ => rfl
  | m + 1, hm => by
    have h0 : m < T0.numBlocks := by omega
    have h1 : m < (appendCyclicBlocks T0 C J).numBlocks := by show m < T0.numBlocks + J; omega
    rw [(appendCyclicBlocks T0 C J).L_succ_of_lt F h1, T0.L_succ_of_lt F h0, appendCyclicBlocks_L_of_le m (by omega),
      appendCyclicBlocks_y_eq_of_lt T0 C J ⟨m, h1⟩ h0, range_comp_finCast]

theorem appendCyclicBlocks_L_add : ∀ l ≤ J, (appendCyclicBlocks T0 C J).stageField F (T0.numBlocks + l) = C.levelField (T0.stageField F T0.numBlocks) l
  | 0, _ => appendCyclicBlocks_L_of_le T0 C J F T0.numBlocks le_rfl
  | l + 1, hl => by
    have h1 : T0.numBlocks + l < (appendCyclicBlocks T0 C J).numBlocks := by show T0.numBlocks + l < T0.numBlocks + J; omega
    have h0 : ¬ (T0.numBlocks + l) < T0.numBlocks := by omega
    rw [show T0.numBlocks + (l + 1) = T0.numBlocks + l + 1 by omega, (appendCyclicBlocks T0 C J).L_succ_of_lt F h1,
      appendCyclicBlocks_L_add l (by omega), appendCyclicBlocks_y_eq_of_not_lt T0 C J ⟨T0.numBlocks + l, h1⟩ h0, range_comp_finCast]
    show relAlgClosureAdjoin (C.levelField (T0.stageField F T0.numBlocks) l) (Set.range (C.block (T0.numBlocks + l - T0.numBlocks))) = _
    rw [Nat.add_sub_cancel_left]
    rfl

theorem appendCyclicBlocks_singletonBlockElem (b : ℕ) (hb : b < T0.numBlocks) : singletonBlockElem (appendCyclicBlocks T0 C J) b = singletonBlockElem T0 b := by
  have h1 : b < (appendCyclicBlocks T0 C J).numBlocks := by show b < T0.numBlocks + J; omega
  have e := appendCyclicBlocks_q_of_lt T0 C J ⟨b, h1⟩ hb
  unfold singletonBlockElem
  rw [dif_pos h1, dif_pos hb]
  by_cases hq : 0 < T0.blockLen ⟨b, hb⟩
  · rw [dif_pos hq, dif_pos (by rw [e]; exact hq), appendCyclicBlocks_y_of_lt T0 C J ⟨b, h1⟩ hb]
  · rw [dif_neg hq, dif_neg (by rw [e]; exact hq)]

variable {T0 C J F}

theorem appendCyclicBlocks_exists_eq_add_of_not_lt (b : Fin (appendCyclicBlocks T0 C J).numBlocks) (h : ¬ b.val < T0.numBlocks) :
    ∃ l, l < J ∧ b.val - T0.numBlocks = l ∧ b.val = T0.numBlocks + l := by
  have := b.2; simp only [appendCyclicBlocks_J] at this
  exact ⟨b.val - T0.numBlocks, by omega, rfl, by omega⟩

theorem appendCyclicBlocks_L_of_not_lt (b : Fin (appendCyclicBlocks T0 C J).numBlocks) (h : ¬ b.val < T0.numBlocks) :
    (appendCyclicBlocks T0 C J).stageField F b = C.levelField (T0.stageField F T0.numBlocks) (b.val - T0.numBlocks) := by
  obtain ⟨l, hl, e1, e2⟩ := appendCyclicBlocks_exists_eq_add_of_not_lt b h
  have := appendCyclicBlocks_L_add T0 C J F (b.val - T0.numBlocks) (by omega)
  rwa [show T0.numBlocks + (b.val - T0.numBlocks) = b.val by omega] at this

theorem appendCyclicBlocks_isTower (hT0 : T0.IsBlockTower F) {φ' : ℝ} (hSB : CyclicBlockBreadthConditions F (T0.stageField F T0.numBlocks) φ' C J) :
    (appendCyclicBlocks T0 C J).IsBlockTower F := by
  intro b
  by_cases h : b.val < T0.numBlocks
  · rw [appendCyclicBlocks_L_of_le T0 C J F b h.le, appendCyclicBlocks_y_eq_of_lt T0 C J b h, isBreadthBlock_comp_finCast_iff]
    exact hT0 ⟨b.val, h⟩
  · obtain ⟨l, hl, e1, e2⟩ := appendCyclicBlocks_exists_eq_add_of_not_lt b h
    rw [appendCyclicBlocks_y_eq_of_not_lt T0 C J b h, isBreadthBlock_comp_finCast_iff, e1, e2, appendCyclicBlocks_L_add T0 C J F _ hl.le]
    exact (hSB _ hl).2.1

theorem appendCyclicBlocks_thick (hT0 : T0.IsThick F) {φ' : ℝ} (hSB : CyclicBlockBreadthConditions F (T0.stageField F T0.numBlocks) φ' C J) :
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

theorem appendCyclicBlocks_mem_K (hK0 : ∀ p, T0.elemAt p ∈ K) {φ' : ℝ} (hSB : CyclicBlockBreadthConditions F (T0.stageField F T0.numBlocks) φ' C J) :
    ∀ p, (appendCyclicBlocks T0 C J).elemAt p ∈ K := by
  rintro ⟨b, t⟩
  show (appendCyclicBlocks T0 C J).generator b t ∈ K
  by_cases h : b.val < T0.numBlocks
  · rw [appendCyclicBlocks_y_of_lt T0 C J b h t]; exact hK0 ⟨⟨b.val, h⟩, ⟨t.val, _⟩⟩
  · obtain ⟨l, hl, e1, -⟩ := appendCyclicBlocks_exists_eq_add_of_not_lt b h
    have ht : t.val < C.length l := lt_of_lt_of_eq t.2 (by rw [appendCyclicBlocks_q_of_not_lt T0 C J b h, e1])
    rw [appendCyclicBlocks_y_of_not_lt T0 C J b h t, e1]
    exact (hSB _ hl).1 ⟨t.val, ht⟩

theorem appendCyclicBlocks_isMaxThick (hT0 : T0.IsBlockTower F) (hT0' : T0.IsThick F) {φ' : ℝ}
    (hSB : CyclicBlockBreadthConditions F (T0.stageField F T0.numBlocks) φ' C J) (hinf : ∀ z ∈ K, breadth (C.levelField (T0.stageField F T0.numBlocks) J) z = ⊤) :
    (appendCyclicBlocks T0 C J).IsMaximalThick F := by
  refine ⟨appendCyclicBlocks_isTower hT0 hSB, appendCyclicBlocks_thick hT0' hSB, fun z hz => ?_⟩
  rw [appendCyclicBlocks_J, appendCyclicBlocks_L_add T0 C J F J le_rfl]
  exact hinf z hz

theorem appendCyclicBlocks_lt_cyclicBlockData_q (b : Fin (appendCyclicBlocks T0 C J).numBlocks) (h : ¬ b.val < T0.numBlocks) (t : Fin ((appendCyclicBlocks T0 C J).blockLen b)) :
    t.val < C.length (b.val - T0.numBlocks) := lt_of_lt_of_eq t.2 (appendCyclicBlocks_q_of_not_lt T0 C J b h)

theorem appendCyclicBlocks_sub_lt (b : Fin (appendCyclicBlocks T0 C J).numBlocks) (h : ¬ b.val < T0.numBlocks) : b.val - T0.numBlocks < J := by
  obtain ⟨l, hl, e1, -⟩ := appendCyclicBlocks_exists_eq_add_of_not_lt b h; omega

theorem appendCyclicBlocks_b_of_not_lt {φ' : ℝ} (hSB : CyclicBlockBreadthConditions F (T0.stageField F T0.numBlocks) φ' C J) (b : Fin (appendCyclicBlocks T0 C J).numBlocks)
    (h : ¬ b.val < T0.numBlocks) (t : Fin ((appendCyclicBlocks T0 C J).blockLen b)) :
    (appendCyclicBlocks T0 C J).breadthAt F ⟨b, t⟩ = ((C.breadth φ' (b.val - T0.numBlocks) t.val : ℝ) : EReal) := by
  have h1 := (hSB _ (appendCyclicBlocks_sub_lt b h)).2.2.1 ⟨t.val, appendCyclicBlocks_lt_cyclicBlockData_q b h t⟩
  dsimp only at h1
  show breadth ((appendCyclicBlocks T0 C J).stageField F b) ((appendCyclicBlocks T0 C J).generator b t) = _
  rw [appendCyclicBlocks_y_of_not_lt T0 C J b h, appendCyclicBlocks_L_of_not_lt b h, h1]

theorem appendCyclicBlocks_boundedDifferential_orthogonal_of_not_lt {φ' : ℝ} (hSB : CyclicBlockBreadthConditions F (T0.stageField F T0.numBlocks) φ' C J) (b : Fin (appendCyclicBlocks T0 C J).numBlocks)
    (h : ¬ b.val < T0.numBlocks) :
    (∀ t, differentialVal ((appendCyclicBlocks T0 C J).stageField F b) (boundedDifferential ((appendCyclicBlocks T0 C J).stageField F b) ((appendCyclicBlocks T0 C J).generator b t)) =
      (appendCyclicBlocks T0 C J).breadthAt F ⟨b, t⟩) ∧
    ∀ hh : Fin ((appendCyclicBlocks T0 C J).blockLen b) → Ω,
      differentialVal ((appendCyclicBlocks T0 C J).stageField F b) (∑ t, hh t • boundedDifferential ((appendCyclicBlocks T0 C J).stageField F b) ((appendCyclicBlocks T0 C J).generator b t)) =
                     ⨅ t, (addVal (hh t) + differentialVal ((appendCyclicBlocks T0 C J).stageField F b) (boundedDifferential ((appendCyclicBlocks T0 C J).stageField F b) ((appendCyclicBlocks T0 C J).generator b t))) := by
  have hq := appendCyclicBlocks_q_of_not_lt T0 C J b h
  have hb := appendCyclicBlocks_b_of_not_lt hSB b h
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
      exact (isValuationOrthogonal_comp_finCast_iff hq (fun s : Fin (C.length (b.val - T0.numBlocks)) =>
          boundedDifferential (C.levelField (T0.stageField F T0.numBlocks) (b.val - T0.numBlocks)) (C.elem (b.val - T0.numBlocks) s))).mpr hOr
    exact hO'

theorem appendCyclicBlocks_coeff_mem_residueCoordAlgClosure_of_not_lt {φ' : ℝ} (hSB : CyclicBlockBreadthConditions F (T0.stageField F T0.numBlocks) φ' C J) (b : Fin (appendCyclicBlocks T0 C J).numBlocks)
    (h : ¬ b.val < T0.numBlocks) (t : Fin ((appendCyclicBlocks T0 C J).blockLen b)) :
    C.coeff (b.val - T0.numBlocks) t.val ∈ residueCoordAlgClosure F ∧
      (C.coeff (b.val - T0.numBlocks) t.val ≠ 0 → (((appendCyclicBlocks T0 C J).blockLen b : ℝ) - (t.val : ℝ)) * φ' ∈ divisibleValueGroup K) := by
  have hqR : (((appendCyclicBlocks T0 C J).blockLen b : ℕ) : ℝ) = ((C.length (b.val - T0.numBlocks) : ℕ) : ℝ) := by
    rw [appendCyclicBlocks_q_of_not_lt T0 C J b h]
  have h3 := (hSB _ (appendCyclicBlocks_sub_lt b h)).2.2.2.2.2.1 ⟨t.val, appendCyclicBlocks_lt_cyclicBlockData_q b h t⟩
  dsimp only at h3
  rw [hqR]; exact h3

theorem appendCyclicBlocks_nextTowerElem (φ' : ℝ) (b : Fin (appendCyclicBlocks T0 C J).numBlocks)
    (h : ¬ b.val < T0.numBlocks) (t : Fin ((appendCyclicBlocks T0 C J).blockLen b)) :
    nextTowerElem F (appendCyclicBlocks T0 C J) (fun p => C.coeff (p.1.val - T0.numBlocks) p.2.val) φ' ⟨b, t⟩ =
      C.cyclicSuccessor F φ' (b.val - T0.numBlocks) t.val := by
  have hq := appendCyclicBlocks_q_of_not_lt T0 C J b h
  have hqR : (((appendCyclicBlocks T0 C J).blockLen b : ℕ) : ℝ) = ((C.length (b.val - T0.numBlocks) : ℕ) : ℝ) := by rw [hq]
  unfold nextTowerElem CyclicBlockData.cyclicSuccessor
  by_cases h1 : t.val + 1 < (appendCyclicBlocks T0 C J).blockLen b
  · rw [dif_pos h1, if_pos (by rwa [← hq]), appendCyclicBlocks_y_of_not_lt T0 C J b h]
  · rw [dif_neg h1, if_neg (by rwa [← hq])]
    have e : ∀ s : Fin ((appendCyclicBlocks T0 C J).blockLen b),
        C.coeff (b.val - T0.numBlocks) s.val * F.valuePow ((((appendCyclicBlocks T0 C J).blockLen b : ℝ) - (s.val : ℝ)) * φ') *
          (appendCyclicBlocks T0 C J).generator b s =
        (fun n : ℕ => C.coeff (b.val - T0.numBlocks) n * F.valuePow ((((C.length (b.val - T0.numBlocks) : ℕ) : ℝ) - (n : ℝ)) * φ') *
          C.elem (b.val - T0.numBlocks) n) s.val := by
      intro s; rw [appendCyclicBlocks_y_of_not_lt T0 C J b h, hqR]
    rw [Finset.sum_congr rfl (fun s _ => e s), Fin.sum_univ_eq_sum_range
      (fun n : ℕ => C.coeff (b.val - T0.numBlocks) n * F.valuePow ((((C.length (b.val - T0.numBlocks) : ℕ) : ℝ) - (n : ℝ)) * φ') *
          C.elem (b.val - T0.numBlocks) n) ((appendCyclicBlocks T0 C J).blockLen b), hq]

theorem appendCyclicBlocks_lieDerivativeEstimate_of_cyclicLieEstimate {φ' : ℝ} (E : Derivation k Ω Ω) (hSB : CyclicBlockBreadthConditions F (T0.stageField F T0.numBlocks) φ' C J)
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
  rw [appendCyclicBlocks_b_of_not_lt hSB b h t] at h2 ⊢
  rw [appendCyclicBlocks_L_of_not_lt b h, appendCyclicBlocks_nextTowerElem φ' b h t]
  have h2' : ((C.breadth φ' (b.val - T0.numBlocks) t.val - C.ε (b.val - T0.numBlocks) : ℝ) : EReal) < differentialVal (T0.stageField F T0.numBlocks) ω := by
    rw [EReal.coe_sub]; exact h2
  have key := hSH _ (appendCyclicBlocks_sub_lt b h) t.val (appendCyclicBlocks_lt_cyclicBlockData_q b h t) ω h1 h2'
  rw [← EReal.coe_add, ← add_assoc]; exact key

end

end

end Foliation.Curves.Local.ThickTowers
