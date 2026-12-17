import Foliation.Curves.Local.ThickTowers.AdmissibilityRules

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem foldl_comp_eq_comp_foldl_id {α : Type*} (L : List (α → α)) (g : α → α) :
    L.foldl (· ∘ ·) g = g ∘ L.foldl (· ∘ ·) id := by
  induction L generalizing g with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldl_cons]
    rw [ih (g ∘ a), ih (id ∘ a)]
    rfl

theorem blockEvalScaled_eq_of_eq_above {d d' : T.Index → Ω × ℝ} {j : ℕ} (h : ∀ p : T.Index, j ≤ p.1.val → d p = d' p)
    (C : ℝ) {b : ℕ} (hb : j ≤ b) : blockEvalScaled F T d C b = blockEvalScaled F T d' C b := by
  funext z
  unfold blockEvalScaled
  split_ifs with hbJ
  · have : blockData T d ⟨b, hbJ⟩ = blockData T d' ⟨b, hbJ⟩ := by
      unfold blockData
      have e : ∀ t, d ⟨⟨b, hbJ⟩, t⟩ = d' ⟨⟨b, hbJ⟩, t⟩ := fun t => h _ hb
      simp only [e]
    rw [this]
  · rfl

theorem evalAlong_eq_of_eq_above {d d' : T.Index → Ω × ℝ} {j : ℕ} (h : ∀ p : T.Index, j ≤ p.1.val → d p = d' p)
    (C : ℝ) (l : ℕ) : evalAlong F T d C j l = evalAlong F T d' C j l := by
  unfold evalAlong
  congr 1
  apply List.map_congr_left
  intro i _
  exact blockEvalScaled_eq_of_eq_above h C (Nat.le_add_right j i)

theorem evalAlong_self (d : T.Index → Ω × ℝ) (C : ℝ) (l : ℕ) (z : Ω) : evalAlong F T d C l l z = z := by
  simp [evalAlong]

theorem evalAlong_succ (d : T.Index → Ω × ℝ) (C : ℝ) {j l : ℕ} (hjl : j < l) (z : Ω) :
    evalAlong F T d C j l z = blockEvalScaled F T d C j (evalAlong F T d C (j + 1) l z) := by
  unfold evalAlong
  obtain ⟨n, hn⟩ : ∃ n, l - j = n + 1 := ⟨l - j - 1, by omega⟩
  have hn' : l - (j + 1) = n := by omega
  rw [hn, hn', List.range_succ_eq_map, List.map_cons, List.foldl_cons, foldl_comp_eq_comp_foldl_id, List.map_map]
  have e : ((fun i => blockEvalScaled F T d C (j + i)) ∘ Nat.succ) = fun i => blockEvalScaled F T d C (j + 1 + i) := by
    funext i
    simp only [Function.comp]
    congr 1
    omega
  rw [e]
  simp

theorem xpow_mul_xpow_neg (hF : F.IsMonomialFrame) {C : ℝ} (hC : C ∈ divisibleValueGroup K) : F.valuePow C * F.valuePow (-C) = 1 := by
  rw [← hF.valuePow_add _ hC _ ((divisibleValueGroup K).neg_mem hC), add_neg_cancel, xpow_zero hF]

theorem xpow_mul_evalAlong_mem_chart (hF : F.IsMonomialFrame) (hL9 : ChartEvaluationProperties K F) (hT : T.IsBlockTower F) (c : TowerChart F T)
    (hc : c.IsTowerChart) {C : ℝ} (hC : C ∈ divisibleValueGroup K) {h : Ω} (hx : F.valuePow C * h ∈ c.stageRing T.numBlocks) :
    ∀ l ≤ T.numBlocks, F.valuePow C * evalAlong F T c.dataPairs C l T.numBlocks h ∈ c.stageRing l := by
  have key : ∀ n l, l + n = T.numBlocks → F.valuePow C * evalAlong F T c.dataPairs C l T.numBlocks h ∈ c.stageRing l := by
    intro n
    induction n with
    | zero =>
      intro l hl
      simp only [Nat.add_zero] at hl
      subst hl
      rw [evalAlong_self]; exact hx
    | succ n ih =>
      intro l hl
      have hlJ : l < T.numBlocks := by omega
      have ih' := ih (l + 1) (by omega)
      rw [evalAlong_succ c.dataPairs C hlJ]
      set z := evalAlong F T c.dataPairs C (l + 1) T.numBlocks h
      have hev := (hL9.1 T hT c hc).1 ⟨l, hlJ⟩
      have hb : blockData T c.dataPairs ⟨l, hlJ⟩ = c.blockData ⟨l, hlJ⟩ := rfl
      unfold blockEvalScaled
      rw [dif_pos hlJ, hb, ← mul_assoc, xpow_mul_xpow_neg hF hC, one_mul, ← hev.2.1 _ ih']
      exact hev.1.1 _ ih'
  intro l hl
  exact key (T.numBlocks - l) l (by omega)

namespace RuleIngredients
variable (I : RuleIngredients F T)

theorem centreDivisibilityExponent_congr {d d' : T.Index → Ω × ℝ} {p : T.Index} (h : d p = d' p) : I.centreDivisibilityExponent d p = I.centreDivisibilityExponent d' p := by
  unfold centreDivisibilityExponent centreOffset; rw [h]

theorem centreOffset_congr {d d' : T.Index → Ω × ℝ} {p : T.Index} (h : d p = d' p) : I.centreOffset d p = I.centreOffset d' p := by
  unfold centreOffset; rw [h]

theorem dependsOnlyAbove_chartRequirementRules (hG : ∀ p : T.Index, DependsOnlyAbove p.1.val (I.constantPartFn p)) (j : ℕ) : DependsOnlyAbove j (I.requirementRules j) := by
  intro d d' h
  by_cases hj0 : j = 0
  · subst hj0
    have : d = d' := funext fun p => h p (Nat.zero_le _)
    rw [this]
  · simp only [requirementRules, hj0, if_false, List.append_nil]
    have e1 : (indexList T).flatMap (fun p => if p.1.val = j then I.indexItems d p else []) =
        (indexList T).flatMap (fun p => if p.1.val = j then I.indexItems d' p else []) := by
      congr 1
      funext p
      split_ifs with hp
      · have hdp : d p = d' p := h p (le_of_eq hp.symm)
        have hGp : I.constantPartFn p d = I.constantPartFn p d' := hG p d d' fun p' hp' => h p' (hp ▸ hp')
        simp only [indexItems, centreDivisibilityExponent_congr I hdp, centreOffset_congr I hdp, hGp]
      · rfl
    have e2 : I.evaluationItems j d = I.evaluationItems j d' := by
      simp only [evaluationItems, evalAlong_eq_of_eq_above h]
    rw [e1, e2]

theorem minGapDifference_eq_of_eq_above (hG : ∀ p : T.Index, DependsOnlyAbove p.1.val (I.constantPartFn p)) {d d' : T.Index → Ω × ℝ}
    (h : ∀ p : T.Index, I.tieCount ≤ p.1.val → d p = d' p) : I.minGapDifference d = I.minGapDifference d' := by
  classical
  unfold minGapDifference gapDifferences
  congr 1
  congr 1
  · apply Finset.image_congr
    intro pp hpp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_univ,
      true_and] at hpp
    obtain ⟨h1, h2, -⟩ := hpp
    have e1 : d pp.1 = d' pp.1 := h _ h1
    have e2 : d pp.2 = d' pp.2 := h _ (h2 ▸ h1)
    simp only [gap, dataExponent, e1, e2]
  · have hf : (univ.filter (fun p : T.Index => I.tieCount ≤ p.1.val ∧ I.constantPartFn p d ≠ 0)) =
        (univ.filter (fun p : T.Index => I.tieCount ≤ p.1.val ∧ I.constantPartFn p d' ≠ 0)) := by
      apply Finset.filter_congr
      intro p _
      constructor
      · rintro ⟨hp, hne⟩
        exact ⟨hp, by rwa [← hG p d d' fun p' hp' => h p' (le_trans hp hp')]⟩
      · rintro ⟨hp, hne⟩
        exact ⟨hp, by rwa [hG p d d' fun p' hp' => h p' (le_trans hp hp')]⟩
    rw [hf]
    apply Finset.image_congr
    intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hp
    simp only [hG p d d' fun p' hp' => h p' (le_trans hp.1 hp')]

theorem dependsOnlyAbove_admissibleData (hG : ∀ p : T.Index, DependsOnlyAbove p.1.val (I.constantPartFn p)) (b : Fin T.numBlocks) :
    DependsOnlyAbove (b.val + 1) (I.admissibleData b) := by
  intro d d' h
  have hw : b.val + 1 = I.tieCount → I.tieGapBound d = I.tieGapBound d' := by
    intro hb
    unfold tieGapBound
    rw [I.minGapDifference_eq_of_eq_above hG fun p hp => h p (hb ▸ hp)]
  ext db
  simp only [admissibleData, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun hb hB t => (hw hb) ▸ h4 hb hB t⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun hb hB t => (hw hb).symm ▸ h4 hb hB t⟩

theorem chart_rho_lt_breadth {c : TowerChart F T} (hc : c.IsTowerChart) (hbR : ∀ p, T.breadthAt F p = ((I.breadth p : ℝ) : EReal))
    (p : T.Index) : c.radius p < I.breadth p := by
  obtain ⟨ha, -, hlt⟩ := hc.isBlockData p.1 p.2
  have hle : addVal (T.generator p.1 p.2 - c.center p) ≤ T.breadthAt F p :=
    le_iSup (fun a : T.stageField F p.1 => addVal (T.elemAt p - (a : Ω))) ⟨c.center p, ha⟩
  have := lt_of_lt_of_le hlt hle
  rw [hbR p] at this
  exact EReal.coe_lt_coe_iff.1 this

theorem exists_blockData_of_lt_breadth (hbR : ∀ p, T.breadthAt F p = ((I.breadth p : ℝ) : EReal)) (b : Fin T.numBlocks)
    (ρ : Fin (T.blockLen b) → ℝ) (hρΓ : ∀ t, ρ t ∈ divisibleValueGroup K) (hρb : ∀ t, ρ t < I.breadth ⟨b, t⟩) :
    ∃ db : BlockData Ω (T.blockLen b), db.radius = ρ ∧ IsBlockData K (T.stageField F b) (T.generator b) db := by
  have hc : ∀ t, ∃ a : T.stageField F b, ((ρ t : ℝ) : EReal) < addVal (T.generator b t - (a : Ω)) := by
    intro t
    have h1 : ((ρ t : ℝ) : EReal) < T.breadthAt F ⟨b, t⟩ := by rw [hbR]; exact EReal.coe_lt_coe_iff.2 (hρb t)
    exact lt_iSup_iff.1 h1
  choose a ha using hc
  exact ⟨⟨fun t => (a t : Ω), ρ⟩, rfl, fun t => ⟨(a t).2, hρΓ t, ha t⟩⟩

theorem fine_of_gap_lt (hbR : ∀ p, T.breadthAt F p = ((I.breadth p : ℝ) : EReal)) (b : Fin T.numBlocks) (db : BlockData Ω (T.blockLen b))
    {g0 : ℝ} (rho0 : ℝ) (hg : ∀ t, I.breadth ⟨b, t⟩ - db.radius t < g0) :
    IsFineForThresholds (T.stageField F b) (T.generator b) db g0 rho0 := by
  intro t
  have hb : Derivations.breadth (T.stageField F b) (T.generator b t) = ((I.breadth ⟨b, t⟩ : ℝ) : EReal) := hbR ⟨b, t⟩
  refine ⟨fun _ => ?_, fun h => absurd h (by rw [hb]; exact EReal.coe_ne_top _)⟩
  unfold BlockData.gap
  rw [hb, ← EReal.coe_sub]
  exact EReal.coe_lt_coe_iff.2 (hg t)

theorem tieGapBound_pos (he0 : 0 < I.exponentMargin) (hτ : 0 < I.τ) (d : T.Index → Ω × ℝ) : 0 < I.tieGapBound d := by
  unfold tieGapBound
  split_ifs with h
  · exact lt_min h (lt_min he0 (by linarith))
  · exact lt_min he0 (by linarith)

theorem exists_fine_mem_admissibleData (hΓ : divisibleValueGroup K ≠ ⊥) (hR0 : I.baseChart.IsTowerChart) (hbR : ∀ p, T.breadthAt F p = ((I.breadth p : ℝ) : EReal))
    (hB1 : ∀ p : T.Index, I.tieCount ≤ p.1.val → I.breadth p = I.β p.1 + (p.2.val : ℝ) * I.φ')
    (hφ'Γ : I.coeffsVanish = false → I.φ' ∈ divisibleValueGroup K) (he0 : 0 < I.exponentMargin) (hτ : 0 < I.τ)
    (b : Fin T.numBlocks) (d : T.Index → Ω × ℝ) (g0 rho0 : ℝ) (hg0 : 0 < g0) :
    ∃ db ∈ I.admissibleData b d, IsFineForThresholds (T.stageField F b) (T.generator b) db g0 rho0 := by
  classical
  have h0b : ∀ t, I.baseChart.radius ⟨b, t⟩ < I.breadth ⟨b, t⟩ := fun t => I.chart_rho_lt_breadth hR0 hbR ⟨b, t⟩

  obtain ⟨ρ, hρΓ, hρ0, hρb, hρg, hpat, hw⟩ : ∃ ρ : Fin (T.blockLen b) → ℝ, (∀ t, ρ t ∈ divisibleValueGroup K) ∧
      (∀ t, I.baseChart.radius ⟨b, t⟩ ≤ ρ t) ∧ (∀ t, ρ t < I.breadth ⟨b, t⟩) ∧ (∀ t, I.breadth ⟨b, t⟩ - ρ t < g0) ∧
      (I.tieCount ≤ b.val → (if I.coeffsVanish then
        ∀ t t' : Fin (T.blockLen b), t'.val = t.val + 1 → I.breadth ⟨b, t'⟩ - ρ t' < I.breadth ⟨b, t⟩ - ρ t
      else ∀ t t' : Fin (T.blockLen b), ρ t' - t'.val * I.φ' = ρ t - t.val * I.φ')) ∧
      (b.val + 1 = I.tieCount → I.coeffsVanish = true → ∀ t, I.breadth ⟨b, t⟩ - ρ t < I.tieGapBound d) := by
    by_cases hy : I.tieCount ≤ b.val
    · have hnw : ¬ b.val + 1 = I.tieCount := by omega
      cases hB : I.coeffsVanish
      ·
        have hφ := hφ'Γ hB
        let r0 : ℕ → ℝ := fun t => if h : t < T.blockLen b then I.baseChart.radius ⟨b, ⟨t, h⟩⟩ else 0
        obtain ⟨rj, hrj, -, hpos, hlt, hall⟩ := exists_equalGap_exponents (divisibleValueGroup K) hΓ (T.blockLen b) (I.β b)
          I.φ' hφ r0 (fun t ht => by
            have := h0b ⟨t, ht⟩
            rw [hB1 ⟨b, ⟨t, ht⟩⟩ hy] at this
            simpa [r0, ht] using this) g0 hg0
        refine ⟨fun t => rj + (t.val : ℝ) * I.φ', fun t => (hall t.val t.2).1, fun t => ?_,
          fun t => ?_, fun t => ?_, fun _ => ?_, fun h => absurd h hnw⟩
        · have := (hall t.val t.2).2.1
          simpa [r0, t.2] using this
        · rw [hB1 ⟨b, t⟩ hy]; linarith
        · rw [hB1 ⟨b, t⟩ hy]; linarith
        · simp only [Bool.false_eq_true, if_false]
          intro t t'; ring
      ·
        let bb : ℕ → ℝ := fun t => if h : t < T.blockLen b then I.breadth ⟨b, ⟨t, h⟩⟩ else 1
        let r0 : ℕ → ℝ := fun t => if h : t < T.blockLen b then I.baseChart.radius ⟨b, ⟨t, h⟩⟩ else 0
        obtain ⟨rr, hrr, hdec⟩ := exists_decreasingGap_exponents (divisibleValueGroup K) hΓ (T.blockLen b) bb r0
          (fun t ht => by simpa [bb, r0, ht] using h0b ⟨t, ht⟩) g0 hg0
        refine ⟨fun t => rr t.val, fun t => (hrr t.val t.2).1, fun t => ?_, fun t => ?_, fun t => ?_,
          fun _ => ?_, fun h => absurd h hnw⟩
        · have := (hrr t.val t.2).2.1; simpa [r0, t.2] using this
        · have := (hrr t.val t.2).2.2.1; simp only [bb, t.2, dif_pos] at this; linarith
        · have := (hrr t.val t.2).2.2.2.1; simpa [bb, t.2] using this
        · simp only [if_true]
          intro t t' htt'
          have := hdec t.val (by omega)
          have e : t'.val = t.val + 1 := htt'
          have h1 : bb (t.val + 1) = I.breadth ⟨b, t'⟩ := by
            simp only [bb, ← e, t'.2, dif_pos]
          have h2 : rr (t.val + 1) = rr t'.val := by rw [e]
          have h3 : bb t.val = I.breadth ⟨b, t⟩ := by simp only [bb, t.2, dif_pos]
          rw [h1, h2, h3] at this
          exact this
    ·
      let cb : ℝ := if b.val + 1 = I.tieCount ∧ I.coeffsVanish = true then Min.min g0 (I.tieGapBound d) else g0
      have hcb : 0 < cb := by
        simp only [cb]; split_ifs
        · exact lt_min hg0 (I.tieGapBound_pos he0 hτ d)
        · exact hg0
      have hx : ∀ t : Fin (T.blockLen b), ∃ r ∈ divisibleValueGroup K, I.baseChart.radius ⟨b, t⟩ ≤ r ∧ 0 < I.breadth ⟨b, t⟩ - r ∧
          I.breadth ⟨b, t⟩ - r < cb := fun t =>
        exists_exponent_gap_lt (divisibleValueGroup K) hΓ _ _ cb (h0b t) hcb
      choose ρ hρΓ hρ0 hρpos hρc using hx
      refine ⟨ρ, hρΓ, hρ0, fun t => by linarith [hρpos t], fun t => ?_, fun h => absurd h hy,
        fun hb hB t => ?_⟩
      · have : cb ≤ g0 := by simp only [cb]; split_ifs <;> simp
        linarith [hρc t]
      · have : cb = Min.min g0 (I.tieGapBound d) := by simp only [cb, hb, hB, and_self, if_true]
        have := hρc t
        linarith [min_le_right g0 (I.tieGapBound d)]
  obtain ⟨db, hdbρ, hdb⟩ := I.exists_blockData_of_lt_breadth hbR b ρ hρΓ hρb
  subst hdbρ
  exact ⟨db, ⟨hdb, hρ0, hpat, hw⟩, I.fine_of_gap_lt hbR b db rho0 hρg⟩

theorem exists_chart_meets_ruleFamily (hΓ : divisibleValueGroup K ≠ ⊥) (hOC : ExistsChartWithRequirements K F) (hT : T.IsBlockTower F)
    (hR0 : I.baseChart.IsTowerChart) (hbR : ∀ p, T.breadthAt F p = ((I.breadth p : ℝ) : EReal))
    (hG : ∀ p : T.Index, DependsOnlyAbove p.1.val (I.constantPartFn p))
    (hB1 : ∀ p : T.Index, I.tieCount ≤ p.1.val → I.breadth p = I.β p.1 + (p.2.val : ℝ) * I.φ')
    (hφ'Γ : I.coeffsVanish = false → I.φ' ∈ divisibleValueGroup K) (he0 : 0 < I.exponentMargin) (hτ : 0 < I.τ)
    (Q : ℝ → RequirementRules T) (hQ : ∀ γ, (Q γ).IsAdmissible F) :
    ∃ c : TowerChart F T, c.IsTowerChart ∧ (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) ∧ (I.ruleFamily Q).Meets c := by
  have hRR : (I.ruleFamily Q).IsAdmissible F :=
    isAdmissible_union (toPrimitiveRules_isAdmissible _ (I.dependsOnlyAbove_chartRequirementRules hG)) (withDataExponent_isAdmissible Q hQ _ 0)
  obtain ⟨a1, a2, a3, a4, a5⟩ := hRR
  obtain ⟨c, hc, hadm, hmeet⟩ := hOC T hT (I.ruleFamily Q).required (I.ruleFamily Q).latticeExponents (I.ruleFamily Q).maxIdealExponents (I.ruleFamily Q).residueConstants
    I.admissibleData a1 a2 a3 a4 a5 (I.dependsOnlyAbove_admissibleData hG) (fun b d db hdb => hdb.1)
    (fun b d g0 rho0 hg0 => I.exists_fine_mem_admissibleData hΓ hR0 hbR hB1 hφ'Γ he0 hτ b d g0 rho0 hg0)
  exact ⟨c, hc, hadm, hmeet⟩

end RuleIngredients

end Foliation.Curves.Local.ThickTowers
