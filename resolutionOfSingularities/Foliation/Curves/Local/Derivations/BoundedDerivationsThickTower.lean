import Foliation.Curves.Local.Derivations.BasisFieldsChartChange
import Foliation.Curves.Local.Derivations.NegLogNormBasic

universe u

namespace Foliation.Curves.Local.Derivations

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] {K : IntermediateField k Ω}
  {F : MonomialFrame K} {T : BlockTower Ω}

theorem norm_xpow_eq_exp_neg (hF : F.IsMonomialFrame) {δ : ℝ} (hδ : δ ∈ divisibleValueGroup K) : ‖F.valuePow δ‖ = Real.exp (-δ) := by
  have hv := hF.addValReal_valuePow δ hδ
  unfold addValReal at hv
  have hpos : 0 < ‖F.valuePow δ‖ := norm_pos_iff.2 (hF.valuePow_ne_zero δ hδ)
  rw [show -δ = Real.log ‖F.valuePow δ‖ by linarith, Real.exp_log hpos]

theorem neg_log_le_derivationOrderOn_of_norm_le (L : IntermediateField k Ω) (θ : L → Ω) {C : ℝ} (hC : 0 < C)
    (hb : ∀ a : L, a ≠ 0 → ‖θ a‖ ≤ C * ‖(a : Ω)‖) : ((-Real.log C : ℝ) : EReal) ≤ derivationOrderOn L θ := by
  rw [le_derivationOrderOn_iff']
  intro a ha
  have ha' : (a : Ω) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  rw [nu_of_ne ha', ← EReal.coe_add, coe_le_nu_iff']
  unfold addValReal
  have hpos : 0 < ‖(a : Ω)‖ := norm_pos_iff.2 ha'
  calc ‖θ a‖ ≤ C * ‖(a : Ω)‖ := hb a ha
    _ = Real.exp (-(-Real.log C + -Real.log ‖(a : Ω)‖)) := by
      rw [neg_add, neg_neg, neg_neg, Real.exp_add, Real.exp_log hC, Real.exp_log hpos]

theorem subset_henselizationIn (C : Set Ω) : C ⊆ henselizationIn k C := fun _ hx =>
  Algebra.mem_sInf.2 fun _ hH => hH.1 hx

theorem TowerChart.R_le_succ (c : TowerChart F T) (j : ℕ) : c.stageRing j ≤ c.stageRing (j + 1) := by
  intro x hx
  show x ∈ stageRing c (j + 1)
  unfold stageRing
  split_ifs
  · exact subset_henselizationIn _ (Or.inl hx)
  · exact hx

theorem TowerChart.R_monotone (c : TowerChart F T) : Monotone c.stageRing := monotone_nat_of_le_succ (R_le_succ c)

theorem TowerChart.u_mem_R_length (c : TowerChart F T) (p : T.Index) : c.normalizedCoord p ∈ c.stageRing T.numBlocks := by
  refine R_monotone c (show p.1.val + 1 ≤ T.numBlocks from p.1.2) ?_
  show c.normalizedCoord p ∈ stageRing c (p.1.val + 1)
  unfold stageRing
  rw [dif_pos p.1.2]
  exact subset_henselizationIn _ (Or.inr ⟨p.2, rfl⟩)

theorem exists_real_eta_of_thick (h : IsStandardFramedSetup K F) (hT : T.IsBlockTower F) (hthick : T.IsThick F) {c0 : TowerChart F T}
    (hc0 : c0.IsTowerChart) : ∃ η0 : ℝ, c0.totalGap = (η0 : EReal) := by
  have hb : ∀ p : T.Index, ∃ β : ℝ, T.breadthAt F p = (β : EReal) := by
    intro p
    have h1 : ((c0.radius p : ℝ) : EReal) < addVal (T.elemAt p - c0.center p) := (hc0.isBlockData p.1 p.2).2.2
    have h2 : addVal (T.elemAt p - c0.center p) ≤ T.breadthAt F p :=
      le_iSup (fun a : T.stageField F p.1 => addVal (T.elemAt p - (a : Ω))) ⟨c0.center p, a_mem_L_own_block h hT hc0 p⟩
    have h3 := lt_of_lt_of_le h1 h2
    have h4 := hthick p
    induction hbp : T.breadthAt F p using EReal.rec with
    | bot => rw [hbp] at h3; exact absurd h3 (not_lt_bot)
    | coe β => exact ⟨β, rfl⟩
    | top => exact absurd hbp h4
  choose β hβ using hb
  refine ⟨∑ p, (β p - c0.radius p), ?_⟩
  unfold TowerChart.totalGap
  rw [eReal_coe_finset_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hβ p, EReal.coe_sub]

theorem derivation_apply_eq_mul_of_monoUnit (h : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) (a : T.stageField F T.numBlocks)
    (hmu : c.IsMonomialTimesUnit T.numBlocks (addValReal (a : Ω)) a) (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (hθ : θ ∈ c.logDerivations) : ∃ g ∈ c.stageRing T.numBlocks, ((θ a : T.stageField F T.numBlocks) : Ω) = a * g := by
  obtain ⟨ha0, hγ, he, hei, -⟩ := hmu
  have hγQ : addValReal (a : Ω) ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_Lat hc.isBaseChart hγ
  obtain ⟨n, hn⟩ := exists_eq_sum_zsmul_gam_of_mem_Lat c.toBaseChart hγ
  have hxmem : F.valuePow (addValReal (a : Ω)) ∈ T.stageField F T.numBlocks := L_le_L_top T F 0 (xpow_mem_frameFieldAlgClosure h.2 hγQ)
  set xL : T.stageField F T.numBlocks := ⟨F.valuePow (addValReal (a : Ω)), hxmem⟩ with hxLdef
  have hxL0 : xL ≠ 0 := fun h0 => h.2.valuePow_ne_zero _ hγQ (congrArg Subtype.val h0)
  have hg : ∀ i, ∃ gi : T.stageField F T.numBlocks, MemChartRing c gi ∧ θ (coordInTopField c (.inl i)) = coordInTopField c (.inl i) * gi := by
    intro i
    have hcv := coe_coordInTopField (c := c) (e := .inl i) (xp_mem_L_top h.2 hc i)
    obtain ⟨r, hr, hreq⟩ := hθ.2 i (coordInTopField c (.inl i)) hcv
    have hxp0 : c.monomial i ≠ 0 := base_xp_ne_zero h.2 hc.isBaseChart i
    have hr' : r = ((θ (coordInTopField c (.inl i)) : T.stageField F T.numBlocks) : Ω) / c.monomial i := by
      rw [hreq]; field_simp
    have hrL : r ∈ T.stageField F T.numBlocks := by
      rw [hr']; exact div_mem (θ (coordInTopField c (.inl i))).2 (xp_mem_L_top h.2 hc i)
    refine ⟨⟨r, hrL⟩, hr, Subtype.ext ?_⟩
    rw [hreq, IntermediateField.coe_mul, hcv]
    rfl
  choose gi hgiR hgi using hg
  have hLx : HasLogDeriv θ xL (∑ i, n i • gi i) := by
    have hx : xL = ∏ i, (coordInTopField c (.inl i)) ^ (n i) := by
      apply Subtype.ext
      rw [intermediateField_coe_finset_prod, hxLdef]
      simp only [intermediateField_coe_zpow, fun i => coe_coordInTopField (c := c) (e := .inl i) (xp_mem_L_top h.2 hc i)]
      show F.valuePow (addValReal (a : Ω)) = ∏ i, c.monomial i ^ n i
      rw [hn, xpow_sum_zsmul_gam h.2 hc.isBaseChart n]
    rw [hx]
    exact hasLogDeriv_prod _ _ _ fun i _ =>
      hasLogDeriv_zpow (coordInTopField_inl_ne_zero h hc i) (by unfold HasLogDeriv; rw [hgi i, smul_eq_mul]) (n i)
  set e : T.stageField F T.numBlocks := xL⁻¹ * a with hedef
  have hecoe : (e : Ω) = F.valuePow (-addValReal (a : Ω)) * a := by
    rw [hedef, IntermediateField.coe_mul, IntermediateField.coe_inv, xpow_neg h.2 hγQ]
  have heicoe : ((e⁻¹ : T.stageField F T.numBlocks) : Ω) = F.valuePow (addValReal (a : Ω)) * (a : Ω)⁻¹ := by
    rw [IntermediateField.coe_inv, hecoe, xpow_neg h.2 hγQ, mul_inv, inv_inv, mul_comm]
  have heR : MemChartRing c e := by unfold MemChartRing; rw [hecoe]; exact he
  have heiR : MemChartRing c e⁻¹ := by unfold MemChartRing; rw [heicoe]; exact hei
  have ha0' : a ≠ 0 := fun h0 => ha0 (by rw [h0]; rfl)
  have he0 : e ≠ 0 := mul_ne_zero (inv_ne_zero hxL0) ha0'
  have hLe : HasLogDeriv θ e (e⁻¹ * θ e) := by
    unfold HasLogDeriv; rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ he0, one_mul]
  have hprod := hasLogDeriv_mul hLx hLe
  have hxe : xL * e = a := by rw [hedef, ← mul_assoc, mul_inv_cancel₀ hxL0, one_mul]
  rw [hxe] at hprod
  have hnR : ∀ i, MemChartRing c (n i • gi i) := fun i => by
    rw [zsmul_eq_mul]
    have : ((n i : ℤ) : T.stageField F T.numBlocks) = algebraMap k (T.stageField F T.numBlocks) (n i : k) := by simp
    rw [this]
    exact memChartRing_mul (memChartRing_algebraMap _) (hgiR i)
  refine ⟨((∑ i, n i • gi i + e⁻¹ * θ e : T.stageField F T.numBlocks) : Ω),
    memChartRing_add (memChartRing_sum _ _ fun i _ => hnR i) (memChartRing_mul heiR (memChartRing_apply_of_mem_Lam hθ heR)), ?_⟩
  unfold HasLogDeriv at hprod
  rw [hprod, smul_eq_mul, IntermediateField.coe_mul]

theorem norm_basisDerivation_le_exp_eta_mul (h : IsStandardFramedSetup K F) (h7 : ChartRingsRegularHenselisation K F) (h10 : ChartDerivationLatticeBasis K F) (hD1 : ValueGroupAndRankBounds K F)
    (hD8 : ExistsChartSmallEtaWithRequirements K F) (hT : T.IsBlockTower F) (hthick : T.IsThick F) {c0 : TowerChart F T}
    (hc0 : c0.IsTowerChart) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) {η0 : ℝ} (hη : c0.totalGap = (η0 : EReal))
    (a : T.stageField F T.numBlocks) (ha : a ≠ 0) :
    ‖((c0.basisDerivation e a : T.stageField F T.numBlocks) : Ω)‖ ≤ Real.exp η0 * ‖(a : Ω)‖ := by
  classical
  have ha' : (a : Ω) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  set γ := addValReal (a : Ω) with hγdef
  have hγQ : γ ∈ divisibleValueGroup K := hD1.1 _ ha'
  obtain ⟨S, hS⟩ := hc0.isBaseChart.residueField_fg
  let Req : ℕ → (T.Index → Ω × ℝ) → Finset Ω := fun j _ =>
    if j = T.numBlocks then Finset.univ.image c0.normalizedCoord ∪ {F.valuePow (-γ) * a, F.valuePow γ * (a : Ω)⁻¹} else ∅
  let E : ℕ → (T.Index → Ω × ℝ) → Finset ℝ := fun _ _ => Finset.univ.image c0.exponent ∪ {γ}
  let Ep : ℕ → (T.Index → Ω × ℝ) → Finset ℝ := fun _ _ => if γ = 0 then ∅ else {|γ|}
  let cs : ℕ → (T.Index → Ω × ℝ) → Finset Ω := fun _ _ => S
  have hna : ‖(a : Ω)‖ = Real.exp (-γ) := by
    rw [hγdef]; unfold addValReal; rw [neg_neg, Real.exp_log (norm_pos_iff.2 ha')]
  have hn1 : ‖F.valuePow (-γ) * a‖ = 1 := by
    rw [norm_mul, norm_xpow_eq_exp_neg h.2 (neg_mem hγQ), hna, ← Real.exp_add]; simp
  have hn2 : ‖F.valuePow γ * (a : Ω)⁻¹‖ = 1 := by
    rw [norm_mul, norm_xpow_eq_exp_neg h.2 hγQ, norm_inv, hna]
    exact mul_inv_cancel₀ (Real.exp_pos _).ne'
  have hxLJ : ∀ δ ∈ divisibleValueGroup K, F.valuePow δ ∈ T.stageField F T.numBlocks := fun δ hδ => L_le_L_top T F 0 (xpow_mem_frameFieldAlgClosure h.2 hδ)
  have hReq : ∀ j d, (↑(Req j d) : Set Ω) ⊆ normLeOneIn (T.stageField F j) := by
    intro j d x hx
    simp only [Req] at hx
    split_ifs at hx with hj
    · subst hj
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
        exact ((h7 T hT c0 hc0).2 T.numBlocks le_rfl).1 (TowerChart.u_mem_R_length c0 p)
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨mul_mem (hxLJ _ (neg_mem hγQ)) a.2, hn1.le⟩
        · rw [Finset.mem_singleton] at hx
          subst hx
          exact ⟨mul_mem (hxLJ _ hγQ) (inv_mem a.2), hn2.le⟩
    · simp at hx
  have hE : ∀ j d, ∀ e ∈ E j d, e ∈ divisibleValueGroup K := by
    intro j d x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hc0.isBaseChart.exponent_mem i
    · rw [Finset.mem_singleton.1 hx]; exact hγQ
  have hEp : ∀ j d, ∀ e ∈ Ep j d, e ∈ divisibleValueGroup K ∧ 0 < e := by
    intro j d x hx
    simp only [Ep] at hx
    split_ifs at hx with hγ0
    · simp at hx
    · rw [Finset.mem_singleton.1 hx]
      refine ⟨?_, abs_pos.2 hγ0⟩
      rcases abs_choice γ with h' | h' <;> rw [h']
      exacts [hγQ, neg_mem hγQ]
  have hcs : ∀ j d, (↑(cs j d) : Set Ω) ⊆ residueCoordAlgClosure F := by
    intro j d x hx
    apply hc0.isBaseChart.residueField_le
    rw [hS]
    exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
  obtain ⟨c, hc, -, hreq⟩ := hD8 T hT hthick 1 one_pos Req E Ep cs
    (fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    hReq hE hEp hcs
  obtain ⟨hR, hEl, hEpm, hcsk⟩ := hreq T.numBlocks le_rfl
  have hRJ : ∀ x ∈ Finset.univ.image c0.normalizedCoord ∪ {F.valuePow (-γ) * a, F.valuePow γ * (a : Ω)⁻¹},
      x ∈ c.stageRing T.numBlocks := fun x hx => hR (by simp only [Req, if_pos rfl]; exact_mod_cast hx)
  have hu0 : ∀ p, c0.normalizedCoord p ∈ c.stageRing T.numBlocks := fun p => hRJ _ (by simp)
  have hlat : c0.lattice ≤ c.lattice := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨i, rfl⟩; exact hEl _ (by simp [E]))
  have hkap : c0.residueField ≤ c.residueField := by
    rw [hS]
    apply IntermediateField.adjoin_le_iff.2
    rintro x (⟨j, rfl⟩ | hx)
    · obtain ⟨S', hS'⟩ := hc.isBaseChart.residueField_fg
      rw [hS']
      exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
    · exact hcsk hx
  have habs : F.valuePow |γ| ∈ c.stageRing 0 := by
    by_cases hγ0 : γ = 0
    · rw [hγ0, abs_zero, xpow_zero h.2]; exact one_mem _
    · exact (hEpm |γ| (by simp [Ep, hγ0])).1
  have hmu : c.IsMonomialTimesUnit T.numBlocks γ a :=
    ⟨ha', hEl γ (by simp [E]), hRJ _ (by simp), hRJ _ (by simp), habs⟩
  obtain ⟨-, -, hση, -, ⟨s, hs, hsL⟩, -⟩ :=
    chartLatticeComparison_of_chartChangeMatrix K F h h7 h10 T hT hthick c0 c hc0 hc hu0 hlat hkap
  obtain ⟨g, hgR, hgeq⟩ := derivation_apply_eq_mul_of_monoUnit h hc a hmu _ (hsL e)
  rw [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul] at hgeq
  set σ := ∑ p, (c.radius p - c0.radius p)
  have hσQ : σ ∈ divisibleValueGroup K :=
    Submodule.sum_mem _ fun p _ => sub_mem (hc.isBlockData p.1 p.2).2.1 (hc0.isBlockData p.1 p.2).2.1
  have hsn : ‖(s : Ω)‖ = Real.exp (-σ) := by rw [hs, norm_xpow_eq_exp_neg h.2 hσQ]
  have hg1 : ‖g‖ ≤ 1 := (((h7 T hT c hc).2 T.numBlocks le_rfl).1 hgR).2
  have hση : σ ≤ η0 := by rw [hη] at hση; exact EReal.coe_le_coe_iff.1 hση
  have key : ‖((c0.basisDerivation e a : T.stageField F T.numBlocks) : Ω)‖ * Real.exp (-σ) ≤ ‖(a : Ω)‖ := by
    rw [mul_comm, ← hsn, ← norm_mul, hgeq, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hg1
  calc ‖((c0.basisDerivation e a : T.stageField F T.numBlocks) : Ω)‖
      = ‖((c0.basisDerivation e a : T.stageField F T.numBlocks) : Ω)‖ * Real.exp (-σ) * Real.exp σ := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ ‖(a : Ω)‖ * Real.exp σ := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
    _ ≤ ‖(a : Ω)‖ * Real.exp η0 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hση) (norm_nonneg _)
    _ = Real.exp η0 * ‖(a : Ω)‖ := mul_comm _ _

theorem neg_eta_le_derivationOrderOn_basisDerivation (h : IsStandardFramedSetup K F) (h7 : ChartRingsRegularHenselisation K F) (h10 : ChartDerivationLatticeBasis K F) (hD1 : ValueGroupAndRankBounds K F)
    (hD8 : ExistsChartSmallEtaWithRequirements K F) (hT : T.IsBlockTower F) (hthick : T.IsThick F) {c0 : TowerChart F T}
    (hc0 : c0.IsTowerChart) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    -c0.totalGap ≤ derivationOrderOn (T.stageField F T.numBlocks) (fun a => ((c0.basisDerivation e a : T.stageField F T.numBlocks) : Ω)) := by
  obtain ⟨η0, hη⟩ := exists_real_eta_of_thick h hT hthick hc0
  have := neg_log_le_derivationOrderOn_of_norm_le (T.stageField F T.numBlocks) (fun a => ((c0.basisDerivation e a : T.stageField F T.numBlocks) : Ω))
    (Real.exp_pos η0) (fun a ha => norm_basisDerivation_le_exp_eta_mul h h7 h10 hD1 hD8 hT hthick hc0 e hη a ha)
  rw [Real.log_exp] at this
  rw [hη, ← EReal.coe_neg]
  exact this

noncomputable def mulLeftLinearMap (L : IntermediateField k Ω) (s : Ω) : L →ₗ[L] Ω where
  toFun x := s * (x : Ω)
  map_add' x y := by push_cast; ring
  map_smul' m x := by
    show s * ((m * x : L) : Ω) = m • (s * (x : Ω))
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul]
    ring

theorem bot_lt_derivationOrderOn_derivation_of_thick (h : IsStandardFramedSetup K F) (h7 : ChartRingsRegularHenselisation K F) (h10 : ChartDerivationLatticeBasis K F) (hD1 : ValueGroupAndRankBounds K F)
    (hD8 : ExistsChartSmallEtaWithRequirements K F) (hT : T.IsBlockTower F) (hthick : T.IsThick F)
    (θ : Derivation k (T.stageField F T.numBlocks) Ω) : ⊥ < derivationOrderOn (T.stageField F T.numBlocks) (fun a => θ a) := by
  classical
  have := h.1.1
  obtain ⟨c0, hc0, -, -⟩ := hD8 T hT hthick 1 one_pos (fun _ _ => ∅) (fun _ _ => ∅)
    (fun _ _ => ∅) (fun _ _ => ∅)
    (fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (by intro j d; simp) (by intro j d; simp) (by intro j d; simp) (by intro j d; simp)
  obtain ⟨η0, hη⟩ := exists_real_eta_of_thick h hT hthick hc0
  let s : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → Ω := fun e =>
    if e.isLeft then θ (coordInTopField c0 e) / c0.coord e else θ (coordInTopField c0 e)
  let D' : Derivation k (T.stageField F T.numBlocks) Ω :=
    θ - ∑ e, (mulLeftLinearMap (T.stageField F T.numBlocks) (s e)).compDer (c0.basisDerivation e)
  have hD'app : ∀ a, D' a = θ a - ∑ e, s e * ((c0.basisDerivation e a : T.stageField F T.numBlocks) : Ω) := by
    intro a
    simp only [D', Derivation.sub_apply, derivation_finset_sum_apply]
    rfl
  have hkill : ∀ e', D' (coordInTopField c0 e') = 0 := by
    intro e'
    rw [hD'app]
    simp only [basisDerivation_coordInTopField h h10 hT hc0]
    have : ∀ e, s e * ((if e = e' then (if e.isLeft then coordInTopField c0 e else 1) else 0 : T.stageField F T.numBlocks) : Ω)
        = if e = e' then s e * ((if e.isLeft then coordInTopField c0 e else 1 : T.stageField F T.numBlocks) : Ω) else 0 := by
      intro e; split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rcases e' with i | j | p
    · simp only [s, Sum.isLeft_inl, if_true]
      rw [coe_coordInTopField (c := c0) (e := .inl i) (xp_mem_L_top h.2 hc0 i)]
      change θ _ - θ _ / c0.monomial i * c0.monomial i = 0
      rw [div_mul_cancel₀ _ (base_xp_ne_zero h.2 hc0.isBaseChart i), sub_self]
    · simp [s]
    · simp [s]
  have hmemk : ∀ e', c0.coord e' ∈ derivationKernelField D' := by
    intro e'
    have := mem_derivationKernelField_of_apply_eq_zero (D := D') (hkill e')
    rwa [coe_coordInTopField (coord_mem_L_top h hT hc0 e')] at this
  have hall := L_le_derivationKernelField_of_charZero (M := Ω) h.2 hc0 D' T.numBlocks (fun i => hmemk (.inl i))
    (fun j => hmemk (.inr (.inl j))) (fun p _ => hmemk (.inr (.inr p))) T.numBlocks le_rfl
  have hexp : ∀ a : T.stageField F T.numBlocks, θ a = ∑ e, s e * ((c0.basisDerivation e a : T.stageField F T.numBlocks) : Ω) := by
    intro a
    have := apply_eq_zero_of_mem_derivationKernelField (D := D') (a := a) (hall a.2)
    rw [hD'app] at this
    exact sub_eq_zero.1 this
  set C := (∑ e, ‖s e‖ + 1) * Real.exp η0 with hCdef
  have hC : 0 < C := mul_pos (by positivity) (Real.exp_pos _)
  have hb : ∀ a : T.stageField F T.numBlocks, a ≠ 0 → ‖θ a‖ ≤ C * ‖(a : Ω)‖ := by
    intro a ha
    rw [hexp a]
    calc ‖∑ e, s e * ((c0.basisDerivation e a : T.stageField F T.numBlocks) : Ω)‖
        ≤ ∑ e, ‖s e * ((c0.basisDerivation e a : T.stageField F T.numBlocks) : Ω)‖ := norm_sum_le _ _
      _ ≤ ∑ e, ‖s e‖ * (Real.exp η0 * ‖(a : Ω)‖) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (norm_basisDerivation_le_exp_eta_mul h h7 h10 hD1 hD8 hT hthick hc0 e hη a ha) (norm_nonneg _)
      _ = (∑ e, ‖s e‖) * Real.exp η0 * ‖(a : Ω)‖ := by rw [Finset.sum_mul, Finset.sum_mul]; simp [mul_assoc]
      _ ≤ C * ‖(a : Ω)‖ := by
          rw [hCdef]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  exact lt_of_lt_of_le (EReal.bot_lt_coe _) (neg_log_le_derivationOrderOn_of_norm_le _ _ hC hb)

end Foliation.Curves.Local.Derivations

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem chartDerivationsMonomialAndBounded (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) (hD1 : ValueGroupAndRankBounds K F)
    (h7 : ChartRingsRegularHenselisation K F) (hD8 : ExistsChartSmallEtaWithRequirements K F) (h10 : ChartDerivationLatticeBasis K F) : ChartDerivationsMonomialAndBounded K F :=
  ⟨fun _T _hT _c hc a _ha hmu θ hθ => derivation_apply_eq_mul_of_monoUnit h hc a hmu θ hθ,
    fun _T hT hthick _c0 hc0 e => neg_eta_le_derivationOrderOn_basisDerivation h h7 h10 hD1 hD8 hT hthick hc0 e,
    fun _T hT hthick θ => bot_lt_derivationOrderOn_derivation_of_thick h h7 h10 hD1 hD8 hT hthick θ⟩

end Foliation.Curves.Local.Derivations
