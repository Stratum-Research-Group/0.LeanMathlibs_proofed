import Foliation.Curves.Local.ThickTowers.DerivationOrderOnFrameField
import Foliation.Curves.Local.ThickTowers.AdaptedTowerStatements

namespace Foliation.Curves.Local.ThickTowers

open Derivations

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [CharZero Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

def blockElemsBelow (T : BlockTower Ω) (j : ℕ) : Set Ω := {v | ∃ p : T.Index, p.1.val < j ∧ T.elemAt p = v}

theorem L_eq_relAlgClosure_adjoin_blockElemsBelow (T : BlockTower Ω) : ∀ j ≤ T.numBlocks,
    T.stageField F j = relAlgClosure (IntermediateField.adjoin k (Set.range F.valueCoord ∪ Set.range F.residueCoord ∪ blockElemsBelow T j)) := by
  intro j
  induction j with
  | zero =>
    intro _
    have : blockElemsBelow T 0 = ∅ := by
      ext v; simp only [blockElemsBelow, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, hp, -⟩; exact absurd hp (Nat.not_lt_zero _)
    rw [this, Set.union_empty]; rfl
  | succ j ih =>
    intro hj
    have hjJ : j < T.numBlocks := hj
    rw [BlockTower.L_succ_of_lt T F hjJ, ih hjJ.le]
    unfold relAlgClosureAdjoin
    apply le_antisymm
    · apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
      rw [IntermediateField.adjoin_le_iff]
      rintro z (hz | ⟨t, rfl⟩)
      · refine relAlgClosure_mono (IntermediateField.adjoin.mono _ _ _ ?_) hz
        rintro v ((hv | hv) | ⟨p, hp, rfl⟩)
        · exact Or.inl (Or.inl hv)
        · exact Or.inl (Or.inr hv)
        · exact Or.inr ⟨p, by omega, rfl⟩
      · exact Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin k _ (Or.inr ⟨⟨⟨j, hjJ⟩, t⟩, by simp, rfl⟩))
    · apply relAlgClosure_mono
      rw [IntermediateField.adjoin_le_iff]
      rintro v ((hv | hv) | ⟨p, hp, rfl⟩)
      · exact IntermediateField.subset_adjoin k _
          (Or.inl (Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin k _ (Or.inl (Or.inl hv)))))
      · exact IntermediateField.subset_adjoin k _
          (Or.inl (Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin k _ (Or.inl (Or.inr hv)))))
      · rcases Nat.lt_or_ge p.1.val j with h | h
        · exact IntermediateField.subset_adjoin k _
            (Or.inl (Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin k _ (Or.inr ⟨p, h, rfl⟩))))
        · have hpj : p.1 = ⟨j, hjJ⟩ := Fin.ext (show p.1.val = j by omega)
          obtain ⟨b, t⟩ := p
          simp only at hpj
          subst hpj
          exact IntermediateField.subset_adjoin k _ (Or.inr ⟨t, rfl⟩)

theorem exists_bDatum_centre_mem_kh (hF : F.IsMonomialFrame) (hr : 0 < F.valueRank) (hL3 : BreadthNotAttainedAndApproximation K F) {L E : IntermediateField k Ω}
    (hBF : IsBaseField F L) (hEK : E ≤ K) (hLE : L = relAlgClosure E) {y : Ω} (hy : y ∈ completionIn K)
    (g0 rho0 : ℝ) (hg0 : 0 < g0) :
    ∃ a ∈ L, a ∈ henselizationField K ∧ ∃ ρ ∈ divisibleValueGroup K, ((ρ : ℝ) : EReal) < addVal (y - a) ∧
      (breadth L y ≠ ⊤ → breadth L y - ((ρ : ℝ) : EReal) < (g0 : EReal)) ∧ (breadth L y = ⊤ → rho0 < ρ) := by
  obtain ⟨a, ha, ρ, hρ, h1, h2, h3⟩ := exists_bDatum_small_gap (K := K) hF hr L y g0 rho0 hg0
  obtain ⟨a', ha', ha'K, hle⟩ := hL3.2 L E hBF hEK hLE y hy a ha
  exact ⟨a', ha', ha'K, ρ, hρ, lt_of_lt_of_le h1 hle, h2, h3⟩

theorem ereal_sum_le_card_mul {ι : Type*} (s : Finset ι) (x : ι → EReal) {δ : ℝ}
    (h : ∀ p ∈ s, x p ≤ (δ : EReal)) : ∑ p ∈ s, x p ≤ ((s.card * δ : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := add_le_add (h a (Finset.mem_insert_self _ _))
      (ih fun p hp => h p (Finset.mem_insert_of_mem hp))
    refine this.trans (le_of_eq ?_)
    rw [← EReal.coe_add]; congr 1; push_cast; ring

theorem exists_chart_eta_lt_centre_mem_kh (hF : F.IsMonomialFrame) (hD1 : ValueGroupAndRankBounds K F) (hB : TowerFieldsBasicFacts K F) (hL3 : BreadthNotAttainedAndApproximation K F)
    (hL8 : ExistsChartWithRequirements K F) (hT : T.IsMaximalThick F) (hTK : ∀ p, T.elemAt p ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : TowerChart F T, c.IsTowerChart ∧ c.totalGap < (ε : EReal) ∧ ∀ p, c.center p ∈ henselizationField K := by
  classical
  have hr : 0 < F.valueRank := hD1.2.2.1
  set N := Fintype.card T.Index
  set δ := ε / (N + 1) with hδdef
  have hδ : 0 < δ := by positivity
  let Adm : (b : Fin T.numBlocks) → (T.Index → Ω × ℝ) → Set (BlockData Ω (T.blockLen b)) := fun b _ =>
    {db | IsBlockData K (T.stageField F b) (T.generator b) db ∧ ∀ t, db.center t ∈ henselizationField K ∧ db.gap (T.stageField F b) (T.generator b) t < (δ : EReal)}
  have hfine : ∀ (b : Fin T.numBlocks) d (g0 rho0 : ℝ), 0 < g0 →
      ∃ db ∈ Adm b d, IsFineForThresholds (T.stageField F b) (T.generator b) db g0 rho0 := by
    intro b _ g0 rho0 hg0
    have hBF : IsBaseField F (T.stageField F b) :=
      ⟨Foliation.Curves.Local.ThickTowers.relAlgClosure_stageField T b, (hB.2.2.2.1 T hT.1 0 b (Nat.zero_le _)).1, (hB.2.2.2.1 T hT.1 0 b (Nat.zero_le _)).2⟩
    have hEK : IntermediateField.adjoin k (Set.range F.valueCoord ∪ Set.range F.residueCoord ∪ blockElemsBelow T b) ≤ K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro v ((⟨l, rfl⟩ | ⟨j, rfl⟩) | ⟨p, -, rfl⟩)
      · exact hF.valueCoord_mem l
      · exact hF.residueCoord_mem j
      · exact hTK p
    have hLE := L_eq_relAlgClosure_adjoin_blockElemsBelow (F := F) T b (le_of_lt b.isLt)
    choose a ha haK ρ hρ h1 h2 h3 using fun t => exists_bDatum_centre_mem_kh hF hr hL3 hBF hEK hLE
      (subset_closure (hTK ⟨b, t⟩)) (min g0 δ) rho0 (lt_min hg0 hδ)
    refine ⟨⟨a, ρ⟩, ⟨fun t => ⟨ha t, hρ t, h1 t⟩, fun t => ⟨haK t, ?_⟩⟩, fun t => ⟨fun hne => ?_, h3 t⟩⟩
    · exact lt_of_lt_of_le (h2 t (hT.2.1 ⟨b, t⟩)) (EReal.coe_le_coe_iff.mpr (min_le_right _ _))
    · exact lt_of_lt_of_le (h2 t hne) (EReal.coe_le_coe_iff.mpr (min_le_left _ _))
  obtain ⟨c, hc, hadm, -⟩ := hL8 T hT.1 (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅) Adm
    (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (by intro j d z hz; simp at hz) (by intro j d e he; simp at he) (by intro j d e he; simp at he)
    (by intro j d z hz; simp at hz) (fun _ => fun _ _ _ => rfl) (fun _ _ _ hdb => hdb.1) hfine
  refine ⟨c, hc, ?_, fun p => ((hadm p.1).2 p.2).1⟩
  have hsum := ereal_sum_le_card_mul (Finset.univ : Finset T.Index)
    (fun p => T.breadthAt F p - ((c.radius p : ℝ) : EReal)) (δ := δ) (fun p _ => ((hadm p.1).2 p.2).2.le)
  unfold TowerChart.totalGap
  refine lt_of_le_of_lt hsum (EReal.coe_lt_coe_iff.mpr ?_)
  rw [Finset.card_univ, hδdef]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

theorem exists_splitting_chart (hF : F.IsMonomialFrame) (hD1 : ValueGroupAndRankBounds K F) (hB : TowerFieldsBasicFacts K F) (hL3 : BreadthNotAttainedAndApproximation K F)
    (hL8 : ExistsChartWithRequirements K F) (hL15 : MaxThickTowerDerivationStructure K F) {T0 : BlockTower Ω} (hT0 : T0.IsBlockTower F) (hTh0 : T0.IsThick F)
    (hq0 : ∀ b, T0.blockLen b = 1) (hK0 : ∀ p, T0.elemAt p ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ Tn : BlockTower Ω, Tn.IsMaximalThick F ∧ (∀ p, Tn.elemAt p ∈ K) ∧ T0.numBlocks ≤ Tn.numBlocks ∧
      (∀ b : Fin Tn.numBlocks, b.val < T0.numBlocks → Tn.blockLen b = 1 ∧ singletonBlockElem Tn b = singletonBlockElem T0 b) ∧
      ∃ cn : TowerChart F Tn, cn.IsTowerChart ∧ cn.totalGap < (ε : EReal) ∧ ∀ p, cn.center p ∈ henselizationField K := by
  obtain ⟨Tn, hTn, hJ, hold, hnew⟩ := hL15.1 T0 hT0 hTh0
  have hK : ∀ p, Tn.elemAt p ∈ K := by
    rintro ⟨b, t⟩
    rcases Nat.lt_or_ge b.val T0.numBlocks with h | h
    · obtain ⟨-, hy⟩ := hold b h
      have hq1 : T0.blockLen ⟨b, h⟩ = 1 := hq0 _
      have := hy t ⟨t.val, by have := (hold b h).1; have := t.isLt; omega⟩ rfl
      show Tn.generator b t ∈ K
      rw [this]; exact hK0 ⟨⟨b, h⟩, _⟩
    · exact (hnew b h).2 t
  refine ⟨Tn, hTn, hK, hJ, fun b hb => ?_, exists_chart_eta_lt_centre_mem_kh hF hD1 hB hL3 hL8 hTn hK hε⟩
  obtain ⟨hq, hy⟩ := hold b hb
  have hq1 : Tn.blockLen b = 1 := by rw [hq]; exact hq0 _
  refine ⟨hq1, ?_⟩
  have h0 : 0 < Tn.blockLen b := by omega
  have h0' : 0 < T0.blockLen ⟨b, hb⟩ := by rw [hq0]; exact Nat.one_pos
  unfold singletonBlockElem
  rw [dif_pos b.isLt, dif_pos hb, dif_pos h0, dif_pos h0']
  exact hy _ _ rfl

end Foliation.Curves.Local.ThickTowers
