import Foliation.Curves.Local.ThickTowers.AdaptedTowerStatements
import Foliation.Curves.Local.Derivations.FrameTowerBasics
import Foliation.Curves.Local.Derivations.NegLogNormBasic
import Foliation.Curves.Local.ThickTowers.ExponentInequalities

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem set_subset_henselizationIn' (C : Set Ω) : C ⊆ (henselizationIn k C : Set Ω) := fun _ hx =>
  Algebra.mem_sInf.mpr (fun _ hH => hH.1 hx)

theorem chartRing_le_succ {F : MonomialFrame K} {T : BlockTower Ω} (c : TowerChart F T) (j : ℕ) : c.stageRing j ≤ c.stageRing (j + 1) := by
  intro x hx
  show x ∈ (if h : j < T.numBlocks then
    henselizationIn k ((c.stageRing j : Set Ω) ∪ Set.range (fun t => c.normalizedCoord ⟨⟨j, h⟩, t⟩)) else c.stageRing j)
  split_ifs with h
  · exact set_subset_henselizationIn' _ (Or.inl hx)
  · exact hx

theorem chartRing_mono {F : MonomialFrame K} {T : BlockTower Ω} (c : TowerChart F T) {j j' : ℕ} (h : j ≤ j') :
    c.stageRing j ≤ c.stageRing j' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (chartRing_le_succ c _)

theorem chartCoord_mem_topRing {F : MonomialFrame K} {T : BlockTower Ω} (c : TowerChart F T) (p : T.Index) : c.normalizedCoord p ∈ c.stageRing T.numBlocks := by
  have h1 : c.normalizedCoord p ∈ c.stageRing (p.1.val + 1) := by
    show c.normalizedCoord p ∈ (if h : p.1.val < T.numBlocks then
      henselizationIn k ((c.stageRing p.1.val : Set Ω) ∪ Set.range (fun t => c.normalizedCoord ⟨⟨p.1.val, h⟩, t⟩)) else c.stageRing p.1.val)
    rw [dif_pos p.1.isLt]
    exact set_subset_henselizationIn' _ (Or.inr ⟨p.2, rfl⟩)
  exact chartRing_mono c (Nat.succ_le_of_lt p.1.isLt) h1

section Lam
variable {F : MonomialFrame K} {T : BlockTower Ω} (c : TowerChart F T)

theorem smul_mem_chartLogDerivations {θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hθ : θ ∈ c.logDerivations) (r : T.stageField F T.numBlocks)
    (hr : (r : Ω) ∈ c.stageRing T.numBlocks) : r • θ ∈ c.logDerivations := by
  refine ⟨fun s hs => ?_, fun i s hs => ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
    exact mul_mem hr (hθ.1 s hs)
  · obtain ⟨g, hg, hgs⟩ := hθ.2 i s hs
    refine ⟨r * g, mul_mem hr hg, ?_⟩
    rw [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, hgs]
    ring

theorem zero_mem_chartLogDerivations : (0 : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) ∈ c.logDerivations :=
  ⟨fun _ _ => by simp, fun _ _ _ => ⟨0, zero_mem _, by simp⟩⟩

theorem add_mem_chartLogDerivations {θ θ' : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (h1 : θ ∈ c.logDerivations) (h2 : θ' ∈ c.logDerivations) :
    θ + θ' ∈ c.logDerivations := by
  refine ⟨fun s hs => ?_, fun i s hs => ?_⟩
  · rw [Derivation.add_apply, IntermediateField.coe_add]
    exact add_mem (h1.1 s hs) (h2.1 s hs)
  · obtain ⟨g, hg, e⟩ := h1.2 i s hs
    obtain ⟨g', hg', e'⟩ := h2.2 i s hs
    exact ⟨g + g', add_mem hg hg', by rw [Derivation.add_apply, IntermediateField.coe_add, e, e']; ring⟩

theorem sum_mem_chartLogDerivations {ι : Type*} (s : Finset ι) (θ : ι → Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (h : ∀ i ∈ s, θ i ∈ c.logDerivations) : ∑ i ∈ s, θ i ∈ c.logDerivations := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_chartLogDerivations c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_chartLogDerivations c (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

end Lam

theorem derivation_sum_smul_apply_coe {L : IntermediateField k Ω} {ι : Type*} (s : Finset ι) (a : ι → L)
    (B : ι → Derivation k L L) (h : L) :
    (((∑ i ∈ s, a i • B i) h : L) : Ω) = ∑ i ∈ s, (a i : Ω) * ((B i h : L) : Ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Derivation.add_apply, IntermediateField.coe_add, ih,
      Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul]

theorem divisibleValueGroup_ne_bot_of_std {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) : divisibleValueGroup K ≠ ⊥ := by
  obtain ⟨a, haK, ha0, ha1⟩ := hStd.1.2.2.exists_norm_ne_one
  intro hbot
  have hmem : addValReal a ∈ divisibleValueGroup K := Submodule.subset_span ⟨a, ⟨haK, ha0⟩, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hl : Real.log ‖a‖ = 0 := by unfold addValReal at hmem; linarith
  rcases Real.log_eq_zero.mp hl with h | h | h
  · exact ha0 (norm_eq_zero.mp h)
  · exact ha1 h
  · linarith [norm_nonneg a]

theorem exists_blockData_forall_gap_lt {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) {T : BlockTower Ω} (hTh : T.IsThick F) (b : Fin T.numBlocks)
    {g : ℝ} (hg : 0 < g) :
    ∃ db : BlockData Ω (T.blockLen b), IsBlockData K (T.stageField F b) (T.generator b) db ∧
      ∀ t, db.gap (T.stageField F b) (T.generator b) t < ((g : ℝ) : EReal) := by
  have key : ∀ t : Fin (T.blockLen b), ∃ a : Ω, ∃ ρ : ℝ, a ∈ T.stageField F b ∧ ρ ∈ divisibleValueGroup K ∧
      ((ρ : ℝ) : EReal) < addVal (T.generator b t - a) ∧
      breadth (T.stageField F b) (T.generator b t) - ((ρ : ℝ) : EReal) < ((g : ℝ) : EReal) := by
    intro t
    have htop : breadth (T.stageField F b) (T.generator b t) ≠ ⊤ := hTh ⟨b, t⟩
    have hbot : breadth (T.stageField F b) (T.generator b t) ≠ ⊥ := by
      intro h
      have h0 : addVal (T.generator b t - ((0 : T.stageField F b) : Ω)) ≤ breadth (T.stageField F b) (T.generator b t) :=
        le_iSup (fun a : T.stageField F b => addVal (T.generator b t - (a : Ω))) 0
      rw [h] at h0
      exact nu_ne_bot' _ (le_bot_iff.mp h0)
    have hβe : breadth (T.stageField F b) (T.generator b t) = (((breadth (T.stageField F b) (T.generator b t)).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    obtain ⟨ρ, hρΓ, hρ1, hρ2⟩ := exists_mem_between_of_ne_bot (divisibleValueGroup K) (divisibleValueGroup_ne_bot_of_std hStd)
      (a := (breadth (T.stageField F b) (T.generator b t)).toReal - g) (b := (breadth (T.stageField F b) (T.generator b t)).toReal) (by linarith)
    have hlt : ((ρ : ℝ) : EReal) < breadth (T.stageField F b) (T.generator b t) := by
      rw [hβe]; exact_mod_cast hρ2
    have hlt' := hlt
    unfold breadth at hlt'
    obtain ⟨a, ha⟩ := lt_iSup_iff.mp hlt'
    refine ⟨a, ρ, a.2, hρΓ, ha, ?_⟩
    rw [hβe, ← EReal.coe_sub]
    exact_mod_cast (by linarith : (breadth (T.stageField F b) (T.generator b t)).toReal - ρ < g)
  choose a ρ ha hρ hlt hgap using key
  exact ⟨⟨a, ρ⟩, fun t => ⟨ha t, hρ t, hlt t⟩, fun t => hgap t⟩

theorem exists_chart_forall_gap_lt {F : MonomialFrame K} (hCF : ChartFacts K F) (hStd : IsStandardFramedSetup K F) {T : BlockTower Ω}
    (hT : T.IsBlockTower F) (hTh : T.IsThick F) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : TowerChart F T, c.IsTowerChart ∧ ∀ p : T.Index, T.breadthAt F p - ((c.radius p : ℝ) : EReal) < ((ε : ℝ) : EReal) := by
  classical
  obtain ⟨c, hc, hadm, -⟩ := hCF.exists_chart_meeting_requirements T hT (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅)
    (fun b _ => {db | IsBlockData K (T.stageField F b) (T.generator b) db ∧
      ∀ t, db.gap (T.stageField F b) (T.generator b) t < ((ε : ℝ) : EReal)})
    (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ _ => by simp) (fun _ _ e he => by simp at he) (fun _ _ e he => by simp at he)
    (fun _ _ => by simp) (fun _ _ _ _ => rfl) (fun _ _ _ h => h.1)
    (fun b _ g0 _ hg0 => by
      obtain ⟨db, hdb, hgap⟩ := exists_blockData_forall_gap_lt hStd hTh b (lt_min hε hg0)
      refine ⟨db, ⟨hdb, fun t => lt_of_lt_of_le (hgap t) (by exact_mod_cast min_le_left _ _)⟩,
        fun t => ⟨fun _ => lt_of_lt_of_le (hgap t) (by exact_mod_cast min_le_right _ _),
          fun htop => absurd htop (hTh ⟨b, t⟩)⟩⟩)
  exact ⟨c, hc, fun p => (hadm p.1).2 p.2⟩

theorem norm_apply_le_of_le_derivationOrderOn {L : IntermediateField k Ω} (θ : Derivation k L L) {N : ℝ}
    (hN : ((N : ℝ) : EReal) ≤ derivationOrderOn L (fun h => (θ h : Ω))) (h : L) (hh : (h : Ω) ≠ 0) :
    ‖((θ h : L) : Ω)‖ ≤ Real.exp (-N) * ‖(h : Ω)‖ := by
  have h0 : h ≠ 0 := fun e => hh (by simp [e])
  have := (le_derivationOrderOn_iff' L _ _).mp hN h h0
  rw [nu_eq_neg_log_norm hh, ← EReal.coe_add, coe_le_nu_iff'] at this
  have hpos : 0 < ‖(h : Ω)‖ := norm_pos_iff.mpr hh
  calc _ ≤ Real.exp (-(N + addValReal (h : Ω))) := this
    _ = Real.exp (-N) * ‖(h : Ω)‖ := by
      unfold addValReal; rw [neg_add, neg_neg, Real.exp_add, Real.exp_log hpos]

theorem norm_xpow_eq_exp_neg {F : MonomialFrame K} (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    ‖F.valuePow γ‖ = Real.exp (-γ) := by
  have h1 := hF.addValReal_valuePow γ hγ
  have hpos : 0 < ‖F.valuePow γ‖ := norm_pos_iff.mpr (hF.valuePow_ne_zero γ hγ)
  unfold addValReal at h1
  rw [← Real.exp_log hpos]
  congr 1
  linarith

end

open ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem exists_chart_scaled_mem_logDerivations {F : MonomialFrame K} (hCF : ChartFacts K F) : ExistsChartDerivationMonomialMultiple K F := by
  classical
  intro hStd T hT hTK Dsh s hsΓ hsφ Q hQ
  have hF : F.IsMonomialFrame := hStd.2
  have hB : TowerFieldsBasicFacts K F := towerFieldsBasicFacts K F hStd
  have hΓ : divisibleValueGroup K ≠ ⊥ := divisibleValueGroup_ne_bot_of_std hStd

  obtain ⟨δ, hδ, hδφ⟩ : ∃ δ : ℝ, 0 < δ ∧
      (((s + δ : ℝ)) : EReal) ≤ derivationOrderOn (T.stageField F T.numBlocks) (fun h => (Dsh h : Ω)) := by
    by_cases htop : derivationOrderOn (T.stageField F T.numBlocks) (fun h => (Dsh h : Ω)) = ⊤
    · exact ⟨1, one_pos, by rw [htop]; exact le_top⟩
    · have hbot : derivationOrderOn (T.stageField F T.numBlocks) (fun h => (Dsh h : Ω)) ≠ ⊥ := ne_bot_of_gt hsφ
      refine ⟨(derivationOrderOn (T.stageField F T.numBlocks) (fun h => (Dsh h : Ω))).toReal - s, ?_, ?_⟩
      · have h1 : (s : EReal) < (((derivationOrderOn (T.stageField F T.numBlocks) (fun h => (Dsh h : Ω))).toReal : ℝ) : EReal) := by
          rwa [EReal.coe_toReal htop hbot]
        have := EReal.coe_lt_coe_iff.mp h1
        linarith
      · rw [show s + ((derivationOrderOn (T.stageField F T.numBlocks) (fun h => (Dsh h : Ω))).toReal - s) =
          (derivationOrderOn (T.stageField F T.numBlocks) (fun h => (Dsh h : Ω))).toReal by ring, EReal.coe_toReal htop hbot]
  obtain ⟨N, hNΓ, hN1, hN2⟩ := exists_mem_between_of_ne_bot (divisibleValueGroup K) hΓ
    (show s + δ / 2 < s + δ by linarith)
  have hNφ : ((N : ℝ) : EReal) ≤ derivationOrderOn (T.stageField F T.numBlocks) (fun h => (Dsh h : Ω)) :=
    le_trans (by exact_mod_cast (by linarith : N ≤ s + δ)) hδφ
  have hε : 0 < δ / (2 * ((Fintype.card T.Index : ℝ) + 1)) := by positivity
  obtain ⟨c0, hc0, hgaps⟩ := exists_chart_forall_gap_lt hCF hStd hT.1 hT.2.1 hε
  have heta : c0.totalGap < ((δ / 2 : ℝ) : EReal) := by
    have h1 : c0.totalGap ≤ (Finset.univ : Finset T.Index).card •
        ((δ / (2 * ((Fintype.card T.Index : ℝ) + 1)) : ℝ) : EReal) := by
      unfold TowerChart.totalGap
      exact Finset.sum_le_card_nsmul _ _ _ (fun p _ => (hgaps p).le)
    have h2 : (Finset.univ : Finset T.Index).card •
        ((δ / (2 * ((Fintype.card T.Index : ℝ) + 1)) : ℝ) : EReal) =
        (((Fintype.card T.Index : ℝ) * (δ / (2 * ((Fintype.card T.Index : ℝ) + 1))) : ℝ) : EReal) := by
      rw [Finset.card_univ]
      have key : ∀ (n : ℕ) (x : ℝ), n • ((x : ℝ) : EReal) = (((n : ℝ) * x : ℝ) : EReal) := by
        intro n x
        induction n with
        | zero => simp
        | succ n ih =>
          rw [succ_nsmul, ih, ← EReal.coe_add]
          congr 1; push_cast; ring
      exact key _ _
    rw [h2] at h1
    refine lt_of_le_of_lt h1 (EReal.coe_lt_coe_iff.mpr ?_)
    have hn : (0 : ℝ) ≤ (Fintype.card T.Index : ℝ) := Nat.cast_nonneg _
    have e1 : (Fintype.card T.Index : ℝ) * (δ / (2 * ((Fintype.card T.Index : ℝ) + 1))) =
        δ / 2 * ((Fintype.card T.Index : ℝ) / ((Fintype.card T.Index : ℝ) + 1)) := by
      field_simp
    rw [e1]
    exact mul_lt_of_lt_one_right (by linarith) ((div_lt_one (by linarith)).mpr (by linarith))

  obtain ⟨hbas, -, -, -, -, hspan, -, -⟩ := hCF.logDerivations_free T hT.1 c0 hc0
  obtain ⟨g, hg⟩ : ∃ g : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → T.stageField F T.numBlocks, ∑ e, g e • c0.basisDerivation e = Dsh :=
    (Submodule.mem_span_range_iff_exists_fun _).mp (by rw [hspan]; exact Submodule.mem_top)
  have hbd : ∀ e, c0.IsBasisDerivation e (c0.basisDerivation e) := fun e => by
    have hex : ∃ θ, c0.IsBasisDerivation e θ := (hbas e).exists
    unfold TowerChart.basisDerivation
    rw [dif_pos hex]
    exact hex.choose_spec
  have hR0OL : ∀ x ∈ c0.stageRing T.numBlocks, x ∈ normLeOneIn (T.stageField F T.numBlocks) := fun x hx =>
    ((hCF.truncations_regularLocal T hT.1 c0 hc0).2 T.numBlocks le_rfl).1 hx
  have hcoordL : ∀ e, c0.coord e ∈ T.stageField F T.numBlocks := by
    intro e
    rcases e with i | j | p
    · exact (hB.2.2.2.1 T hT.1 0 T.numBlocks (Nat.zero_le _)).1 (hB.1 _ (hc0.isBaseChart.exponent_mem i))
    · exact (hB.2.2.2.1 T hT.1 0 T.numBlocks (Nat.zero_le _)).1 (Derivations.le_relAlgClosure _ (t_mem_frameField j))
    · exact (hB.2.2.2.2 T hT.1 c0 hc0 p).2.2
  have hcoef : ∀ e', ((Dsh ⟨c0.coord e', hcoordL e'⟩ : T.stageField F T.numBlocks) : Ω) =
      (g e' : Ω) * (if e'.isLeft then c0.coord e' else 1) := by
    intro e'
    rw [← hg, derivation_sum_smul_apply_coe, Finset.sum_eq_single e']
    · rw [hbd e' e' _ rfl, if_pos rfl]
    · intro e _ hne
      rw [hbd e e' _ rfl, if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have nonleft : ∀ e, e.isLeft = false → ‖c0.coord e‖ ≤ 1 → ‖(g e : Ω)‖ ≤ Real.exp (-N) := by
    intro e hl h1
    have hc := hcoef e
    simp only [hl, Bool.false_eq_true, if_false, mul_one] at hc
    by_cases hz : c0.coord e = 0
    · have h0 : (⟨c0.coord e, hcoordL e⟩ : T.stageField F T.numBlocks) = 0 := Subtype.ext hz
      rw [h0, _root_.map_zero, IntermediateField.coe_zero] at hc
      rw [← hc, norm_zero]
      exact (Real.exp_pos _).le
    · have hb := norm_apply_le_of_le_derivationOrderOn Dsh hNφ ⟨c0.coord e, hcoordL e⟩ hz
      rw [hc] at hb
      calc ‖(g e : Ω)‖ ≤ Real.exp (-N) * ‖c0.coord e‖ := hb
        _ ≤ Real.exp (-N) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = _ := mul_one _
  have hgb : ∀ e, ‖(g e : Ω)‖ ≤ Real.exp (-N) := by
    intro e
    rcases e with i | j | p
    · have hxne : c0.coord (.inl i) ≠ 0 := hF.valuePow_ne_zero _ (hc0.isBaseChart.exponent_mem i)
      have hb := norm_apply_le_of_le_derivationOrderOn Dsh hNφ ⟨c0.coord (.inl i), hcoordL _⟩ hxne
      rw [hcoef] at hb
      simp only [Sum.isLeft_inl, if_true, norm_mul] at hb
      exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr hxne)
    · exact nonleft _ rfl (hF.norm_residueCoord_le_one j)
    · exact nonleft _ rfl (hR0OL _ (chartCoord_mem_topRing c0 p)).2

  have hxNmem : F.valuePow (-N) ∈ T.stageField F T.numBlocks :=
    (hB.2.2.2.1 T hT.1 0 T.numBlocks (Nat.zero_le _)).1 (hB.1 _ (neg_mem hNΓ))
  let xN : T.stageField F T.numBlocks := ⟨F.valuePow (-N), hxNmem⟩
  have hxNg : ∀ e, ((xN * g e : T.stageField F T.numBlocks) : Ω) ∈ normLeOneIn (T.stageField F T.numBlocks) := by
    intro e
    refine ⟨(xN * g e).2, ?_⟩
    rw [IntermediateField.coe_mul, norm_mul]
    show ‖F.valuePow (-N)‖ * ‖(g e : Ω)‖ ≤ 1
    rw [norm_xpow_eq_exp_neg hF (neg_mem hNΓ), neg_neg]
    calc Real.exp N * ‖(g e : Ω)‖ ≤ Real.exp N * Real.exp (-N) :=
          mul_le_mul_of_nonneg_left (hgb e) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  obtain ⟨S, hS⟩ := hc0.isBaseChart.residueField_fg
  obtain ⟨gp, hgp⟩ : ∃ gp : (T.Index → Ω × ℝ) → Finset ℝ, ∀ d, gp d =
      if N - ∑ p, ((d p).2 - c0.radius p) - s ∈ divisibleValueGroup K ∧ 0 < N - ∑ p, ((d p).2 - c0.radius p) - s
      then {N - ∑ p, ((d p).2 - c0.radius p) - s} else ∅ := ⟨_, fun _ => rfl⟩
  have hgpΓ : ∀ d, ∀ e ∈ gp d, e ∈ divisibleValueGroup K ∧ 0 < e := by
    intro d e he
    rw [hgp] at he
    split_ifs at he with hcond
    · rw [Finset.mem_singleton] at he; subst he; exact hcond
    · simp at he
  obtain ⟨ReqL, hReqL⟩ : ∃ A : Finset Ω,
      A = univ.image (fun e => ((xN * g e : T.stageField F T.numBlocks) : Ω)) ∪ univ.image c0.normalizedCoord := ⟨_, rfl⟩
  have hReqLOL : ∀ x ∈ ReqL, x ∈ normLeOneIn (T.stageField F T.numBlocks) := by
    intro x hx
    rw [hReqL, Finset.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hx; exact hxNg e
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx; exact hR0OL _ (chartCoord_mem_topRing c0 p)
  obtain ⟨Req', hReq'⟩ : ∃ f : ℕ → (T.Index → Ω × ℝ) → Finset Ω, ∀ j d,
      f j d = Q.required j d ∪ (if j = T.numBlocks then ReqL else ∅) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨E', hE'⟩ : ∃ f : ℕ → (T.Index → Ω × ℝ) → Finset ℝ, ∀ j d,
      f j d = Q.latticeExponents j d ∪ (if j = 0 then univ.image c0.exponent ∪ gp d else ∅) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Ep', hEp'⟩ : ∃ f : ℕ → (T.Index → Ω × ℝ) → Finset ℝ, ∀ j d,
      f j d = Q.maxIdealExponents j d ∪ (if j = 0 then gp d else ∅) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨cs', hcs'⟩ : ∃ f : ℕ → (T.Index → Ω × ℝ) → Finset Ω, ∀ j d,
      f j d = Q.residueConstants j d ∪ (if j = 0 then S else ∅) := ⟨_, fun _ _ => rfl⟩
  have hdep : ∀ j, DependsOnlyAbove j (Req' j) ∧ DependsOnlyAbove j (E' j) ∧ DependsOnlyAbove j (Ep' j) ∧
      DependsOnlyAbove j (cs' j) := by
    intro j
    obtain ⟨h1, h2, h3, h4⟩ := hQ.1 j
    have hall : j = 0 → ∀ d d' : T.Index → Ω × ℝ, (∀ p : T.Index, j ≤ p.1.val → d p = d' p) → d = d' := by
      intro hj d d' h; funext p; exact h p (by omega)
    refine ⟨fun d d' h => ?_, fun d d' h => ?_, fun d d' h => ?_, fun d d' h => ?_⟩
    · rw [hReq', hReq', h1 d d' h]
    · by_cases hj : j = 0
      · rw [hall hj d d' h]
      · rw [hE', hE', h2 d d' h, if_neg hj, if_neg hj]
    · by_cases hj : j = 0
      · rw [hall hj d d' h]
      · rw [hEp', hEp', h3 d d' h, if_neg hj, if_neg hj]
    · rw [hcs', hcs', h4 d d' h]
  have hReqOL : ∀ j d, (↑(Req' j d) : Set Ω) ⊆ normLeOneIn (T.stageField F j) := by
    intro j d x hx
    rw [Finset.mem_coe, hReq', Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hQ.2.1 j d (Finset.mem_coe.mpr hx)
    · split_ifs at hx with hj
      · subst hj; exact hReqLOL x hx
      · simp at hx
  have hEΓ : ∀ j d, ∀ e ∈ E' j d, e ∈ divisibleValueGroup K := by
    intro j d e he
    rw [hE', Finset.mem_union] at he
    rcases he with he | he
    · exact hQ.2.2.1 j d e he
    · split_ifs at he
      · rcases Finset.mem_union.mp he with he | he
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he; exact hc0.isBaseChart.exponent_mem i
        · exact (hgpΓ d e he).1
      · simp at he
  have hEpΓ : ∀ j d, ∀ e ∈ Ep' j d, e ∈ divisibleValueGroup K ∧ 0 < e := by
    intro j d e he
    rw [hEp', Finset.mem_union] at he
    rcases he with he | he
    · exact hQ.2.2.2.1 j d e he
    · split_ifs at he
      · exact hgpΓ d e he
      · simp at he
  have hcsκ : ∀ j d, (↑(cs' j d) : Set Ω) ⊆ residueCoordAlgClosure F := by
    intro j d x hx
    rw [Finset.mem_coe, hcs', Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hQ.2.2.2.2 j d (Finset.mem_coe.mpr hx)
    · split_ifs at hx
      · have hxk : x ∈ c0.residueField := by
          rw [hS]; exact IntermediateField.subset_adjoin _ _ (Or.inr (Finset.mem_coe.mpr hx))
        exact hc0.isBaseChart.residueField_le hxk
      · simp at hx

  obtain ⟨c, hc, -, hm⟩ := hCF.exists_chart_meeting_requirements T hT.1 Req' E' Ep' cs'
    (fun b _ => {db | IsBlockData K (T.stageField F b) (T.generator b) db})
    hdep hReqOL hEΓ hEpΓ hcsκ (fun _ _ _ _ => rfl) (fun _ _ _ h => h)
    (fun b _ g0 _ hg0 => by
      obtain ⟨db, hdb, hgap⟩ := exists_blockData_forall_gap_lt hStd hT.2.1 b hg0
      exact ⟨db, hdb, fun t => ⟨fun _ => hgap t, fun htop => absurd htop (hT.2.1 ⟨b, t⟩)⟩⟩)
  have hm0 := hm 0 (Nat.zero_le _)
  have hmJ := hm T.numBlocks le_rfl
  have hMeets : Q.Meets c := by
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hm j hj
    refine ⟨fun x hx => h1 ?_, fun e he => h2 e ?_, fun e he => h3 e ?_, fun x hx => h4 ?_⟩
    · rw [Finset.mem_coe, hReq']; exact Finset.mem_union_left _ (Finset.mem_coe.mp hx)
    · rw [hE']; exact Finset.mem_union_left _ he
    · rw [hEp']; exact Finset.mem_union_left _ he
    · rw [Finset.mem_coe, hcs']; exact Finset.mem_union_left _ (Finset.mem_coe.mp hx)
  have hReqJ : ∀ x ∈ ReqL, x ∈ c.stageRing T.numBlocks := by
    intro x hx
    apply hmJ.1
    rw [Finset.mem_coe, hReq', if_pos rfl]
    exact Finset.mem_union_right _ hx
  have hu : ∀ p, c0.normalizedCoord p ∈ c.stageRing T.numBlocks := fun p =>
    hReqJ _ (by rw [hReqL]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
  have hreqg : ∀ e, ((xN * g e : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks := fun e =>
    hReqJ _ (by rw [hReqL]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hlat : c0.lattice ≤ c.lattice := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact hm0.2.1 _ (by
      rw [hE', if_pos rfl]
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hkap : c0.residueField ≤ c.residueField := by
    rw [hS, IntermediateField.adjoin_le_iff]
    rintro x (⟨j, rfl⟩ | hx)
    · obtain ⟨S', hS'⟩ := hc.isBaseChart.residueField_fg
      show F.residueCoord j ∈ c.residueField
      rw [hS']
      exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
    · apply hm0.2.2.2
      rw [Finset.mem_coe, hcs', if_pos rfl]
      exact Finset.mem_union_right _ (Finset.mem_coe.mp hx)

  obtain ⟨-, -, hσeta, -, ⟨sσ, hsσ, hsσLam⟩, -⟩ :=
    hCF.lattice_change_of_chart T hT.1 hT.2.1 c0 c hc0 hc hu hlat hkap
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ∑ p, (c.radius p - c0.radius p) := ⟨_, rfl⟩
  rw [← hσ] at hσeta hsσ
  have hσlt : σ < δ / 2 := EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hσeta heta)
  have hσΓ : σ ∈ divisibleValueGroup K := by
    rw [hσ]
    exact sum_sub_mem (divisibleValueGroup K) univ c.radius c0.radius
      (fun p _ => ⟨(hc.isBlockData p.1 p.2).2.1, (hc0.isBlockData p.1 p.2).2.1⟩)
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ℝ, γ' = N - σ - s := ⟨_, rfl⟩
  have hγpos : 0 < γ' := by rw [hγ']; linarith
  have hγΓ : γ' ∈ divisibleValueGroup K := by
    rw [hγ']; exact (divisibleValueGroup K).sub_mem ((divisibleValueGroup K).sub_mem hNΓ hσΓ) hsΓ
  have hgpc : gp c.dataPairs = {γ'} := by
    have hσdat : ∑ p, ((c.dataPairs p).2 - c0.radius p) = σ := by rw [hσ]; rfl
    rw [hgp, hσdat, ← hγ', if_pos ⟨hγΓ, hγpos⟩]
  have hγLat : γ' ∈ c.lattice := hm0.2.1 _ (by
    rw [hE', if_pos rfl, hgpc]
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hγm0 : F.valuePow γ' ∈ normLtOneInSubalgebra (c.stageRing 0) := hm0.2.2.1 _ (by
    rw [hEp', if_pos rfl, hgpc]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hγmax : F.valuePow γ' ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := ⟨chartRing_mono c (Nat.zero_le _) hγm0.1, hγm0.2⟩

  refine ⟨c, hc, hMeets, γ', hγLat, hγmax,
    ∑ e, (xN * g e) • (sσ • c0.basisDerivation e),
    sum_mem_chartLogDerivations c _ _ (fun e _ => smul_mem_chartLogDerivations c (hsσLam e) _ (hreqg e)), fun h => ?_⟩
  have hW : ((((∑ e, (xN * g e) • (sσ • c0.basisDerivation e)) h : T.stageField F T.numBlocks)) : Ω) =
      ∑ e, (F.valuePow (-N) * (g e : Ω)) * (F.valuePow σ * ((c0.basisDerivation e h : T.stageField F T.numBlocks) : Ω)) := by
    rw [derivation_sum_smul_apply_coe]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, IntermediateField.coe_mul, hsσ]
  have hD : ((Dsh h : T.stageField F T.numBlocks) : Ω) = ∑ e, (g e : Ω) * ((c0.basisDerivation e h : T.stageField F T.numBlocks) : Ω) := by
    rw [← hg]; exact derivation_sum_smul_apply_coe _ _ _ _
  have hx3 : F.valuePow γ' * (F.valuePow (-N) * F.valuePow σ) = F.valuePow (-s) := by
    rw [← hF.valuePow_add (-N) (neg_mem hNΓ) σ hσΓ,
      ← hF.valuePow_add γ' hγΓ (-N + σ) (add_mem (neg_mem hNΓ) hσΓ)]
    congr 1
    rw [hγ']; ring
  rw [hD, hW, ← hx3, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

end Foliation.Curves.Local.ThickTowers
