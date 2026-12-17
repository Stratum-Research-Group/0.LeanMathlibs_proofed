import Foliation.Curves.Local.ThickTowers.SplittingStability
import Foliation.Curves.Local.ThickTowers.ChartFacts
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.NegLogNormBasic

namespace Foliation.Curves.Local.ThickTowers

open Derivations

universe u

section Alg
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

noncomputable def levelCoordField (c : TowerChart F T) (j : ℕ) : IntermediateField k Ω :=
  IntermediateField.adjoin k (c.coord '' {e | BasisIndexAtLevel F T j e})

noncomputable def levelCoordIndices (F : MonomialFrame K) (T : BlockTower Ω) (j : ℕ) : Finset (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) := by
  classical exact Finset.univ.filter (fun e => BasisIndexAtLevel F T j e)

theorem mem_levelCoordIndices {j : ℕ} {e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index} : e ∈ levelCoordIndices F T j ↔ BasisIndexAtLevel F T j e := by
  classical
  unfold levelCoordIndices
  simp

theorem coe_levelCoordIndices (j : ℕ) : ((levelCoordIndices F T j : Finset _) : Set (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index)) =
    {e | BasisIndexAtLevel F T j e} := by
  ext e; simp [mem_levelCoordIndices]

theorem mem_divisibleValueGroup_of_mem_lat' (c : TowerChart F T) (hc : c.IsTowerChart) {γ : ℝ} (hγ : γ ∈ c.lattice) : γ ∈ divisibleValueGroup K := by
  have hle : c.lattice ≤ (divisibleValueGroup K).toAddSubgroup := by
    unfold TowerChart.lattice BaseChart.lattice
    exact (AddSubgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hc.isBaseChart.exponent_mem i)
  exact hle hγ

theorem xpow_mem_adjoin_xp_of_mem_lat (hF : F.IsMonomialFrame) (c : TowerChart F T) (hc : c.IsTowerChart) {γ : ℝ} (hγ : γ ∈ c.lattice) :
    F.valuePow γ ∈ IntermediateField.adjoin k (Set.range c.monomial) := by
  have hγ' : γ ∈ AddSubgroup.closure (Set.range c.toBaseChart.exponent) := hγ
  induction hγ' using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  | zero => rw [xpow_zero hF]; exact one_mem _
  | add x y hx hy ihx ihy =>
    rw [hF.valuePow_add x (mem_divisibleValueGroup_of_mem_lat' c hc hx) y (mem_divisibleValueGroup_of_mem_lat' c hc hy)]; exact mul_mem (ihx hx) (ihy hy)
  | neg x hx ih => rw [xpow_neg hF (mem_divisibleValueGroup_of_mem_lat' c hc hx)]; exact inv_mem (ih hx)

theorem x_mem_adjoin_xp (hF : F.IsMonomialFrame) (c : TowerChart F T) (hc : c.IsTowerChart) (i : Fin F.valueRank) :
    F.valueCoord i ∈ IntermediateField.adjoin k (Set.range c.monomial) := by
  rw [← hF.valuePow_valueCoord i]; exact xpow_mem_adjoin_xp_of_mem_lat hF c hc (hc.isBaseChart.addValReal_valueCoord_mem_lattice i)

theorem coord_mem_levelCoordField (c : TowerChart F T) {j : ℕ} {e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index}
    (he : BasisIndexAtLevel F T j e) : c.coord e ∈ levelCoordField c j :=
  IntermediateField.subset_adjoin k _ ⟨e, he, rfl⟩

theorem basisIndexAtLevel_mono {j j' : ℕ} (h : j ≤ j') {e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index} (he : BasisIndexAtLevel F T j e) :
    BasisIndexAtLevel F T j' e := by
  rcases e with i | i | p
  · trivial
  · trivial
  · exact lt_of_lt_of_le (show p.1.val < j from he) h

theorem levelCoordField_mono (c : TowerChart F T) {j j' : ℕ} (h : j ≤ j') : levelCoordField c j ≤ levelCoordField c j' :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono fun _ he => basisIndexAtLevel_mono h he)

theorem adjoin_xp_le_levelCoordField (c : TowerChart F T) (j : ℕ) :
    IntermediateField.adjoin k (Set.range c.monomial) ≤ levelCoordField c j :=
  IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩; exact coord_mem_levelCoordField c (e := .inl i) trivial)

theorem L_le_relAlgClosure_levelCoordField (hF : F.IsMonomialFrame) (hB : TowerFieldsBasicFacts K F) (hT : T.IsBlockTower F) (c : TowerChart F T)
    (hc : c.IsTowerChart) : ∀ j ≤ T.numBlocks, T.stageField F j ≤ relAlgClosure (levelCoordField c j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [BlockTower.L_zero]
    apply relAlgClosure_mono
    unfold frameField
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact adjoin_xp_le_levelCoordField c 0 (x_mem_adjoin_xp hF c hc i)
    · exact coord_mem_levelCoordField c (e := .inr (.inl i)) trivial
  | succ j ih =>
    intro hj
    have hjJ : j < T.numBlocks := hj
    rw [BlockTower.L_succ_of_lt T F hjJ]
    apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
    rw [IntermediateField.adjoin_le_iff]
    have hmono : relAlgClosure (levelCoordField c j) ≤ relAlgClosure (levelCoordField c (j + 1)) :=
      relAlgClosure_mono (levelCoordField_mono c (Nat.le_succ j))
    rintro z (hz | ⟨t, rfl⟩)
    · exact hmono (ih (le_of_lt hjJ) hz)
    · set p : T.Index := ⟨⟨j, hjJ⟩, t⟩
      have hρ : c.radius p ∈ divisibleValueGroup K := (hc.isBlockData ⟨j, hjJ⟩ t).2.1
      have hx0 : F.valuePow (c.radius p) ≠ 0 := hF.valuePow_ne_zero _ hρ
      have hy : T.generator ⟨j, hjJ⟩ t = c.center p + F.valuePow (c.radius p) * c.normalizedCoord p := by
        show T.elemAt p = _
        unfold TowerChart.normalizedCoord; field_simp; ring
      rw [hy]
      refine add_mem ?_ (mul_mem ?_ ?_)
      · exact hmono (ih (le_of_lt hjJ) ((hB.2.2.2.2 T hT c hc p).1))
      · exact Derivations.le_relAlgClosure _ (adjoin_xp_le_levelCoordField c (j + 1) (xpow_mem_adjoin_xp_of_mem_lat hF c hc (hc.radius_mem_lattice p)))
      · exact Derivations.le_relAlgClosure _ (coord_mem_levelCoordField c (e := .inr (.inr p)) (Nat.lt_succ_self j))

theorem isAlgebraic_levelCoordField (hF : F.IsMonomialFrame) (hB : TowerFieldsBasicFacts K F) (hT : T.IsBlockTower F) (c : TowerChart F T)
    (hc : c.IsTowerChart) {j : ℕ} (hj : j ≤ T.numBlocks) {a : Ω} (ha : a ∈ T.stageField F j) : IsAlgebraic (levelCoordField c j) a :=
  ((mem_relAlgClosure_iff _ a).mp (L_le_relAlgClosure_levelCoordField hF hB hT c hc j hj ha)).isAlgebraic

theorem derivation_eq_zero_on_L_of_coord [CharZero Ω] (hF : F.IsMonomialFrame) (hB : TowerFieldsBasicFacts K F) (hT : T.IsBlockTower F)
    (c : TowerChart F T) (hc : c.IsTowerChart) {j : ℕ} (hj : j ≤ T.numBlocks) (θ : Derivation k Ω Ω)
    (hθ : ∀ e, BasisIndexAtLevel F T j e → θ (c.coord e) = 0) : ∀ a ∈ T.stageField F j, θ a = 0 := by
  intro a ha
  have hle : levelCoordField c j ≤ fieldOfConstants θ :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨e, he, rfl⟩; exact hθ e he)
  exact derivation_eq_zero_of_isAlgebraic_over_killed_subfield θ (levelCoordField c j) (fun b hb => hle hb)
    (isAlgebraic_levelCoordField hF hB hT c hc hj ha)

theorem coord_mem_L (hB : TowerFieldsBasicFacts K F) (hT : T.IsBlockTower F) (c : TowerChart F T)
    (hc : c.IsTowerChart) {j : ℕ} {e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index} (he : BasisIndexAtLevel F T j e) :
    c.coord e ∈ T.stageField F j := by
  have h0j : frameFieldAlgClosure F ≤ T.stageField F j := (hB.2.2.2.1 T hT 0 j (Nat.zero_le _)).1
  rcases e with i | i | p
  · exact h0j (hB.1 _ (hc.isBaseChart.exponent_mem i))
  · exact h0j (Derivations.le_relAlgClosure _ (t_mem_frameField i))
  · have hp : p.1.val < j := he
    exact (hB.2.2.2.1 T hT (p.1.val + 1) j hp).1 (hB.2.2.2.2 T hT c hc p).2.1

end Alg

section Frames
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem norm_eq_exp_addValReal {a : Ω} (ha : a ≠ 0) : ‖a‖ = Real.exp (-addValReal a) := by
  unfold addValReal; rw [neg_neg, Real.exp_log (norm_pos_iff.mpr ha)]

theorem norm_xpow (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : ‖F.valuePow γ‖ = Real.exp (-γ) := by
  rw [norm_eq_exp_addValReal (hF.valuePow_ne_zero γ hγ), hF.addValReal_valuePow γ hγ]

theorem exists_divisibleValueGroup_btwn (hF : F.IsMonomialFrame) (hr : 0 < F.valueRank) {lo hi : ℝ} (h : lo < hi) :
    ∃ ρ ∈ divisibleValueGroup K, lo < ρ ∧ ρ < hi := by
  have hγ0 : addValReal (F.valueCoord ⟨0, hr⟩) ∈ divisibleValueGroup K := addValReal_x_mem_divisibleValueGroup hF _
  have hne : addValReal (F.valueCoord ⟨0, hr⟩) ≠ 0 := hF.valueCoord_linearIndependent.ne_zero ⟨0, hr⟩
  obtain ⟨γ1, hγ1, hpos⟩ : ∃ γ1 ∈ divisibleValueGroup K, 0 < γ1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨-addValReal (F.valueCoord ⟨0, hr⟩), neg_mem hγ0, by linarith⟩
    · exact ⟨addValReal (F.valueCoord ⟨0, hr⟩), hγ0, hgt⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (div_lt_div_of_pos_right h hpos)
  refine ⟨(q : ℝ) * γ1, ?_, ?_, ?_⟩
  · have := (divisibleValueGroup K).smul_mem q hγ1; rwa [Rat.smul_def] at this
  · rwa [div_lt_iff₀ hpos] at hq1
  · rwa [lt_div_iff₀ hpos] at hq2

theorem exists_bDatum_small_gap (hF : F.IsMonomialFrame) (hr : 0 < F.valueRank) (L : IntermediateField k Ω) (y : Ω)
    (g0 rho0 : ℝ) (hg0 : 0 < g0) :
    ∃ a ∈ L, ∃ ρ ∈ divisibleValueGroup K, ((ρ : ℝ) : EReal) < addVal (y - a) ∧
      (breadth L y ≠ ⊤ → breadth L y - ((ρ : ℝ) : EReal) < (g0 : EReal)) ∧ (breadth L y = ⊤ → rho0 < ρ) := by
  by_cases htop : breadth L y = ⊤
  · obtain ⟨a, ha, hlt⟩ := (le_br_iff' L y ⊤).mp (le_of_eq htop.symm) ((rho0 + 1 : ℝ) : EReal)
      (EReal.coe_lt_top _)
    obtain ⟨ρ, hρ, h1, h2⟩ := exists_divisibleValueGroup_btwn hF hr (show rho0 < rho0 + 1 by linarith)
    exact ⟨a, ha, ρ, hρ, lt_trans (EReal.coe_lt_coe_iff.mpr h2) hlt, fun h => absurd htop h,
      fun _ => h1⟩
  · have hbot : breadth L y ≠ ⊥ := by
      intro h
      have : addVal (y - ((0 : L) : Ω)) ≤ breadth L y := by
        unfold breadth; exact le_iSup (fun b : L => addVal (y - (b : Ω))) 0
      rw [h, le_bot_iff] at this
      exact Derivations.nu_ne_bot' _ this
    set b := (breadth L y).toReal
    have hb : breadth L y = (b : EReal) := (EReal.coe_toReal htop hbot).symm
    obtain ⟨a, ha, hlt⟩ := (le_br_iff' L y (b : EReal)).mp hb.symm.le ((b - g0 / 2 : ℝ) : EReal)
      (EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨ρ, hρ, h1, h2⟩ := exists_divisibleValueGroup_btwn hF hr (show b - g0 < b - g0 / 2 by linarith)
    refine ⟨a, ha, ρ, hρ, lt_trans (EReal.coe_lt_coe_iff.mpr h2) hlt, fun _ => ?_,
      fun h => absurd h htop⟩
    rw [hb, ← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith

theorem exists_fine_blockData (hF : F.IsMonomialFrame) (hr : 0 < F.valueRank) (L : IntermediateField k Ω) {q : ℕ}
    (y : Fin q → Ω) (g0 rho0 : ℝ) (hg0 : 0 < g0) :
    ∃ d : BlockData Ω q, IsBlockData K L y d ∧ IsFineForThresholds L y d g0 rho0 := by
  choose a ha ρ hρ h1 h2 h3 using fun t => exists_bDatum_small_gap (K := K) hF hr L (y t) g0 rho0 hg0
  exact ⟨⟨a, ρ⟩, fun t => ⟨ha t, hρ t, h1 t⟩, fun t => ⟨h2 t, h3 t⟩⟩

theorem exists_chart_monoUnit (hF : F.IsMonomialFrame) (hD1 : ValueGroupAndRankBounds K F) (hB : TowerFieldsBasicFacts K F) (hL8 : ExistsChartWithRequirements K F)
    (hT : T.IsBlockTower F) {h : Ω} (hh : h ∈ T.stageField F T.numBlocks) (h0 : h ≠ 0) :
    ∃ c : TowerChart F T, c.IsTowerChart ∧ c.IsMonomialTimesUnit T.numBlocks (addValReal h) h := by
  classical
  have hγ : addValReal h ∈ divisibleValueGroup K := hD1.1 h h0
  have hr : 0 < F.valueRank := hD1.2.2.1
  have h0J : frameFieldAlgClosure F ≤ T.stageField F T.numBlocks := (hB.2.2.2.1 T hT 0 T.numBlocks (Nat.zero_le _)).1
  have hnh : ‖h‖ = Real.exp (-addValReal h) := norm_eq_exp_addValReal h0
  let Req : ℕ → (T.Index → Ω × ℝ) → Finset Ω := fun j _ =>
    if j = T.numBlocks then {F.valuePow (-addValReal h) * h, F.valuePow (addValReal h) * h⁻¹} else ∅
  let Ep : ℕ → (T.Index → Ω × ℝ) → Finset ℝ := fun _ _ => if addValReal h = 0 then ∅ else {|addValReal h|}
  let Adm : (b : Fin T.numBlocks) → (T.Index → Ω × ℝ) → Set (BlockData Ω (T.blockLen b)) :=
    fun b _ => {db | IsBlockData K (T.stageField F b) (T.generator b) db}
  have hReq : ∀ j d, (↑(Req j d) : Set Ω) ⊆ normLeOneIn (T.stageField F j) := by
    intro j d z hz
    by_cases hj : j = T.numBlocks
    · subst hj
      simp only [Req, if_true, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · refine ⟨mul_mem (h0J (hB.1 _ (neg_mem hγ))) hh, ?_⟩
        rw [norm_mul, norm_xpow hF (neg_mem hγ), hnh, ← Real.exp_add]; simp
      · refine ⟨mul_mem (h0J (hB.1 _ hγ)) (inv_mem hh), ?_⟩
        rw [norm_mul, norm_xpow hF hγ, norm_inv, hnh, ← Real.exp_neg, ← Real.exp_add]; simp
    · simp [Req, hj] at hz
  obtain ⟨c, hc, -, hmeet⟩ := hL8 T hT Req (fun _ _ => {addValReal h}) Ep (fun _ _ => ∅) Adm
    (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    hReq (by intro j d e he; simp only [Finset.mem_singleton] at he; subst he; exact hγ)
    (by
      intro j d e he
      by_cases h0' : addValReal h = 0
      · simp [Ep, h0'] at he
      · simp only [Ep, h0', if_false, Finset.mem_singleton] at he
        subst he
        refine ⟨?_, abs_pos.mpr h0'⟩
        rcases abs_choice (addValReal h) with h1 | h1 <;> rw [h1]
        · exact hγ
        · exact neg_mem hγ)
    (by intro j d z hz; simp at hz)
    (fun _ => fun _ _ _ => rfl) (fun _ _ _ hdb => hdb)
    (fun b _ g0 rho0 hg0 => exists_fine_blockData hF hr _ _ g0 rho0 hg0)
  refine ⟨c, hc, h0, (hmeet 0 (Nat.zero_le _)).2.1 _ (Finset.mem_singleton_self _), ?_, ?_, ?_⟩
  · exact (hmeet T.numBlocks le_rfl).1
      (show F.valuePow (-addValReal h) * h ∈ ((Req T.numBlocks c.dataPairs : Finset Ω) : Set Ω) by simp [Req])
  · exact (hmeet T.numBlocks le_rfl).1
      (show F.valuePow (addValReal h) * h⁻¹ ∈ ((Req T.numBlocks c.dataPairs : Finset Ω) : Set Ω) by simp [Req])
  · by_cases h0' : addValReal h = 0
    · rw [h0', abs_zero, xpow_zero hF]; exact one_mem _
    · exact ((hmeet 0 (Nat.zero_le _)).2.2.1 |addValReal h| (by simp [Ep, h0'])).1

theorem norm_basisDerivation_le_of_monoUnit (hL7 : ChartRingsRegularHenselisation K F) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hT : T.IsBlockTower F)
    (c : TowerChart F T) (hc : c.IsTowerChart) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (h : T.stageField F T.numBlocks)
    (h0 : (h : Ω) ≠ 0) (hmu : c.IsMonomialTimesUnit T.numBlocks (addValReal (h : Ω)) h) :
    ‖((c.basisDerivation e h : T.stageField F T.numBlocks) : Ω)‖ ≤ ‖(h : Ω)‖ := by
  have h0' : h ≠ 0 := fun e => h0 (by rw [e]; rfl)
  obtain ⟨g, hg, hθ⟩ := hL14.1 T hT c hc h h0' hmu (c.basisDerivation e) ((hL10 T hT c hc).2.1 e)
  have hg1 : ‖g‖ ≤ 1 := (((hL7 T hT c hc).2 T.numBlocks le_rfl).1 hg).2
  rw [hθ, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hg1

theorem basisDerivationExtension_mem_boundedDerivations_and_extends (hL15 : MaxThickTowerDerivationStructure K F) (hT : T.IsMaximalThick F) (c : TowerChart F T)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    basisDerivationExtension c e ∈ Derivations.boundedDerivations k Ω ∧ ∀ s : T.stageField F T.numBlocks, basisDerivationExtension c e s = ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) := by
  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ Derivations.boundedDerivations k Ω ∧
      ∀ s : T.stageField F T.numBlocks, θ s = ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) :=
    ((hL15.2.2.1 T hT).1 (chartBasisDerivation c e)).exists
  unfold basisDerivationExtension
  rw [dif_pos hex]
  exact hex.choose_spec

theorem chartBasisExtension_eq_basisDerivationExtension (hL15 : MaxThickTowerDerivationStructure K F) (hT : T.IsMaximalThick F) (c : TowerChart F T) :
    chartBasisExtension c hL15 hT = basisDerivationExtension c := by
  funext e
  exact ((hL15.2.2.1 T hT).1 (chartBasisDerivation c e)).unique (chartBasisExtension_spec c hL15 hT e)
    ⟨(basisDerivationExtension_mem_boundedDerivations_and_extends hL15 hT c e).1, fun a => (basisDerivationExtension_mem_boundedDerivations_and_extends hL15 hT c e).2 a⟩

theorem basisDerivationExtension_coord (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hT : T.IsMaximalThick F)
    (c : TowerChart F T) (hc : c.IsTowerChart) (e e' : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    basisDerivationExtension c e (c.coord e') = if e = e' then chartNormalizer c e else 0 := by
  rw [(basisDerivationExtension_mem_boundedDerivations_and_extends hL15 hT c e).2 ⟨c.coord e', chart_coord_mem_L c hT.1 hc hB e'⟩,
    basisDerivation_isBasisDerivation c hc hL10 hT.1 e e' ⟨c.coord e', chart_coord_mem_L c hT.1 hc hB e'⟩ rfl]
  rfl

noncomputable def AlgebraicSplitFrame.ofChartOver (hF : F.IsMonomialFrame) (c : TowerChart F T) (hT : T.IsMaximalThick F)
    (hc : c.IsTowerChart) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F)
    (η : ℝ) (hη : c.totalGap = (η : EReal)) (m : ℕ) (hm : m ≤ T.numBlocks) (B : IntermediateField k Ω)
    (hBm : T.stageField F m = B) : AlgebraicSplitFrame k Ω (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) B :=
  { DualDerivationFrame.ofChart c hT hc hF hL10 hL14 hL15 η hη hB with
    θ := basisDerivationExtension c
    θ_phi := fun p => by
      rw [← chartBasisExtension_eq_basisDerivationExtension hL15 hT c]
      exact (DualDerivationFrame.ofChart c hT hc hF hL10 hL14 hL15 η hη hB).θ_phi p
    apply_coord_self := fun p => by
      rw [← chartBasisExtension_eq_basisDerivationExtension hL15 hT c]
      exact (DualDerivationFrame.ofChart c hT hc hF hL10 hL14 hL15 η hη hB).apply_coord_self p
    apply_coord_of_ne := fun p q hpq => by
      rw [← chartBasisExtension_eq_basisDerivationExtension hL15 hT c]
      exact (DualDerivationFrame.ofChart c hT hc hF hL10 hL14 hL15 η hη hB).apply_coord_of_ne p q hpq
    lowIndices := levelCoordIndices F T m
    coord_mem_of_mem_lowIndices := fun p hp => hBm ▸ coord_mem_L hB hT.1 c hc (mem_levelCoordIndices.mp hp)
    isAlgebraic_adjoin_lowCoords := fun a ha => by
      subst hBm
      have := isAlgebraic_levelCoordField hF hB hT.1 c hc hm ha
      unfold levelCoordField at this
      rw [coe_levelCoordIndices]
      exact this }

noncomputable def AlgebraicSplitFrame.ofChart (hF : F.IsMonomialFrame) (c : TowerChart F T) (hT : T.IsMaximalThick F)
    (hc : c.IsTowerChart) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F)
    (η : ℝ) (hη : c.totalGap = (η : EReal)) (m : ℕ) (hm : m ≤ T.numBlocks) :
    AlgebraicSplitFrame k Ω (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (T.stageField F m) :=
  ofChartOver hF c hT hc hL10 hL14 hL15 hB η hη m hm (T.stageField F m) rfl

theorem AlgebraicSplitFrame.ofChart_θ (hF : F.IsMonomialFrame) (c : TowerChart F T) (hT : T.IsMaximalThick F) (hc : c.IsTowerChart)
    (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (η : ℝ)
    (hη : c.totalGap = (η : EReal)) (m : ℕ) (hm : m ≤ T.numBlocks) :
    (ofChart hF c hT hc hL10 hL14 hL15 hB η hη m hm).θ = basisDerivationExtension c := rfl

theorem AlgebraicSplitFrame.ofChart_ξ (hF : F.IsMonomialFrame) (c : TowerChart F T) (hT : T.IsMaximalThick F) (hc : c.IsTowerChart)
    (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (η : ℝ)
    (hη : c.totalGap = (η : EReal)) (m : ℕ) (hm : m ≤ T.numBlocks) :
    (ofChart hF c hT hc hL10 hL14 hL15 hB η hη m hm).ξ = c.coord := rfl

theorem AlgebraicSplitFrame.ofChart_n (hF : F.IsMonomialFrame) (c : TowerChart F T) (hT : T.IsMaximalThick F) (hc : c.IsTowerChart)
    (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (η : ℝ)
    (hη : c.totalGap = (η : EReal)) (m : ℕ) (hm : m ≤ T.numBlocks) :
    (ofChart hF c hT hc hL10 hL14 hL15 hB η hη m hm).normalizer = chartNormalizer c := rfl

end Frames

section L5
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [CharZero Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem range_eq_singleton_of_card_eq_one {m : ℕ} (hm : m < T.numBlocks) (hq : T.blockLen ⟨m, hm⟩ = 1) {w : Ω}
    (hw : ∀ t, T.generator ⟨m, hm⟩ t = w) : Set.range (T.generator ⟨m, hm⟩) = {w} := by
  ext z; constructor
  · rintro ⟨t, rfl⟩; exact hw t
  · intro hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨0, by omega⟩, hw _⟩

theorem relAlgClosureAdjoin_singleton_eq_L_succ {m : ℕ} (hm : m < T.numBlocks) (hq : T.blockLen ⟨m, hm⟩ = 1) {w : Ω}
    (hw : ∀ t, T.generator ⟨m, hm⟩ t = w) : relAlgClosureAdjoin (T.stageField F m) {w} = T.stageField F (m + 1) := by
  rw [BlockTower.L_succ_of_lt T F hm, range_eq_singleton_of_card_eq_one hm hq hw]

theorem idx_eq_of_card_eq_one {m : ℕ} (hm : m < T.numBlocks) (hq : T.blockLen ⟨m, hm⟩ = 1) (p : T.Index)
    (hp : p.1.val = m) : p = ⟨⟨m, hm⟩, ⟨0, by omega⟩⟩ := by
  obtain ⟨⟨j, hj⟩, t⟩ := p
  simp only at hp
  subst hp
  have hq' : T.blockLen ⟨j, hj⟩ = 1 := hq
  have ht := t.isLt
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp only; omega)))

theorem derivationOrderOn_tieDerivation_eq_of_maxThick (hF : F.IsMonomialFrame) (hD1 : ValueGroupAndRankBounds K F) (hB : TowerFieldsBasicFacts K F) (hL7 : ChartRingsRegularHenselisation K F)
    (hL8 : ExistsChartWithRequirements K F) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (hT : T.IsMaximalThick F) {m : ℕ} (hm : m < T.numBlocks) (hq : T.blockLen ⟨m, hm⟩ = 1) {w : Ω}
    (hw : ∀ t, T.generator ⟨m, hm⟩ t = w) {φ' : ℝ} (hbr : breadth (T.stageField F m) w = ((-φ' : ℝ) : EReal)) :
    ∀ θ : Derivation k Ω Ω, (∀ a ∈ T.stageField F m, θ a = 0) → θ w = 1 →
      derivationOrderOn (relAlgClosureAdjoin (T.stageField F m) {w}) (fun h => θ h) = (φ' : EReal) := by
  intro θ hθL hθw
  have h0q : 0 < T.blockLen ⟨m, hm⟩ := by omega
  set pw : T.Index := ⟨⟨m, hm⟩, ⟨0, h0q⟩⟩ with hpw
  have hwpw : T.elemAt pw = w := hw _
  have hmJ : m + 1 ≤ T.numBlocks := hm
  have hL0m : frameFieldAlgClosure F ≤ T.stageField F m := (hB.2.2.2.1 T hT.1 0 m (Nat.zero_le _)).1
  rw [relAlgClosureAdjoin_singleton_eq_L_succ hm hq hw, derivationOrderOn_eq_coe_iff_derivationOrderEqOn (map_zero θ)]
  refine ⟨fun h hh => ?_, fun c' hc' hbd => ?_⟩
  · by_cases h0 : h = 0
    · subst h0; simp
    have hhJ : h ∈ T.stageField F T.numBlocks := BlockTower.L_mono T F hmJ hh
    obtain ⟨c, hc, hmu⟩ := exists_chart_monoUnit hF hD1 hB hL8 hT.1 hhJ h0
    have hρ : c.radius pw ∈ divisibleValueGroup K := (hc.isBlockData ⟨m, hm⟩ ⟨0, h0q⟩).2.1
    have haL : c.center pw ∈ T.stageField F m := (hB.2.2.2.2 T hT.1 c hc pw).1
    have hxρ : F.valuePow (c.radius pw) ∈ T.stageField F m := hL0m (hB.1 _ hρ)
    have hθu : θ (c.normalizedCoord pw) = F.valuePow (-c.radius pw) := by
      rw [xpow_neg hF hρ]
      unfold TowerChart.normalizedCoord
      rw [hwpw, div_eq_mul_inv, Derivation.leibniz, hθL _ (inv_mem hxρ), map_sub, hθw, hθL _ haL]
      simp
    have hkey : ∀ z ∈ T.stageField F (m + 1), θ z = F.valuePow (-c.radius pw) * basisDerivationExtension c (.inr (.inr pw)) z := by
      have hk := derivation_eq_zero_on_L_of_coord hF hB hT.1 c hc hmJ
        (θ - F.valuePow (-c.radius pw) • basisDerivationExtension c (.inr (.inr pw))) (by
          intro e he
          rw [Derivation.coe_sub, Pi.sub_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
            basisDerivationExtension_coord hL10 hL15 hB hT c hc]
          by_cases hlow : BasisIndexAtLevel F T m e
          · have hne : (Sum.inr (Sum.inr pw) : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) ≠ e := by
              rintro rfl; exact absurd (show pw.1.val < m from hlow) (lt_irrefl _)
            rw [if_neg hne, hθL _ (coord_mem_L hB hT.1 c hc hlow)]; simp
          · rcases e with i | i | p
            · exact absurd trivial hlow
            · exact absurd trivial hlow
            · have h1 : p.1.val < m + 1 := he
              have h2 : ¬ p.1.val < m := hlow
              have hp : p = pw := idx_eq_of_card_eq_one hm hq p (by omega)
              subst hp
              rw [if_pos rfl]
              show θ (c.normalizedCoord pw) - F.valuePow (-c.radius pw) * chartNormalizer c (.inr (.inr pw)) = 0
              simp [hθu, chartNormalizer])
      intro z hz
      have := hk z hz
      rwa [Derivation.coe_sub, Pi.sub_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
        sub_eq_zero] at this
    have hmon := norm_basisDerivation_le_of_monoUnit hL7 hL10 hL14 hT.1 c hc (.inr (.inr pw)) ⟨h, hhJ⟩ h0 hmu
    have hρlt : c.radius pw < -φ' := by
      have h1 : ((c.radius pw : ℝ) : EReal) < addVal (T.elemAt pw - c.center pw) := (hc.isBlockData ⟨m, hm⟩ ⟨0, h0q⟩).2.2
      have h2 : addVal (T.elemAt pw - c.center pw) ≤ breadth (T.stageField F m) w := by
        rw [hwpw]; unfold breadth; exact le_iSup (fun b : T.stageField F m => addVal (w - (b : Ω))) ⟨c.center pw, haL⟩
      exact EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le h1 (h2.trans hbr.le))
    rw [hkey h hh, norm_mul, (basisDerivationExtension_mem_boundedDerivations_and_extends hL15 hT c _).2 ⟨h, hhJ⟩, norm_xpow hF (neg_mem hρ), neg_neg]
    exact mul_le_mul (Real.exp_le_exp.mpr hρlt.le) hmon (norm_nonneg _) (Real.exp_pos _).le
  · obtain ⟨a, ha, hlt⟩ := exists_mem_norm_sub_lt_of_le_br (le_of_eq hbr.symm) (show -c' < -φ' by linarith)
    have hwL : w ∈ T.stageField F (m + 1) := by rw [← hwpw]; exact BlockTower.y_mem_L_succ T F ⟨m, hm⟩ _
    have := hbd (w - a) (sub_mem hwL (BlockTower.L_le_succ T F m ha))
    rw [map_sub, hθw, hθL a ha, sub_zero, norm_one] at this
    rw [neg_neg] at hlt
    have h2 : Real.exp (-c') * ‖w - a‖ < Real.exp (-c') * Real.exp c' :=
      mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith

theorem derivation_mem_of_mem_adjoin (θ : Derivation k Ω Ω) (S : Set Ω) (B : IntermediateField k Ω)
    (hSB : S ⊆ B) (hS : ∀ s ∈ S, θ s ∈ B) : ∀ z ∈ IntermediateField.adjoin k S, θ z ∈ B := by
  let M : IntermediateField k Ω :=
    { carrier := {z | z ∈ B ∧ θ z ∈ B}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        show θ (a * b) ∈ B
        rw [θ.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩
      one_mem' := ⟨one_mem B, by show θ 1 ∈ B; rw [θ.map_one_eq_zero]; exact zero_mem B⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by
        show θ (a + b) ∈ B; rw [map_add]; exact add_mem ha.2 hb.2⟩
      zero_mem' := ⟨zero_mem B, by show θ 0 ∈ B; rw [map_zero]; exact zero_mem B⟩
      algebraMap_mem' := fun c => ⟨B.algebraMap_mem c, by
        show θ (algebraMap k Ω c) ∈ B; rw [θ.map_algebraMap]; exact zero_mem B⟩
      inv_mem' := fun a ha => ⟨inv_mem ha.1, by
        show θ a⁻¹ ∈ B
        rw [θ.leibniz_inv, smul_eq_mul, neg_mul]
        exact neg_mem (mul_mem (pow_mem (inv_mem ha.1) 2) ha.2)⟩ }
  have hle : IntermediateField.adjoin k S ≤ M :=
    IntermediateField.adjoin_le_iff.mpr fun s hs => ⟨hSB hs, hS s hs⟩
  exact fun z hz => (hle hz).2

theorem aeval_mem_of_le {E S : IntermediateField k Ω} (hES : E ≤ S) {x : Ω} (hx : x ∈ S)
    (p : Polynomial E) : Polynomial.aeval x p ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (hES c.2) (pow_mem hx n)

theorem derivation_aeval_mem {E S : IntermediateField k Ω} (θ : Derivation k Ω Ω)
    (hθE : ∀ c ∈ E, θ c ∈ S) {x : Ω} (hx : x ∈ S) (p : Polynomial E) :
    ∃ s ∈ S, θ (Polynomial.aeval x p) =
      s + Polynomial.aeval x (Polynomial.derivative p) * θ x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨s, hs, hps⟩ := hp
    obtain ⟨s', hs', hqs⟩ := hq
    exact ⟨s + s', add_mem hs hs', by
      rw [map_add, map_add, hps, hqs, Polynomial.derivative_add, map_add]; ring⟩
  | monomial n c =>
    refine ⟨x ^ n * θ c, mul_mem (pow_mem hx n) (hθE c c.2), ?_⟩
    rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    rw [show θ ((algebraMap E Ω) c) = θ (c : Ω) from rfl]
    ring

theorem derivation_mapsTo_relAlgClosure (θ : Derivation k Ω Ω) (E : IntermediateField k Ω)
    (hE : ∀ c ∈ E, θ c ∈ relAlgClosure E) : ∀ a ∈ relAlgClosure E, θ a ∈ relAlgClosure E := by
  intro a ha
  have hint : IsIntegral E a := (mem_relAlgClosure_iff E a).mp ha
  have : CharZero E := (algebraMap E Ω).charZero
  obtain ⟨s, hs, heq⟩ := derivation_aeval_mem θ hE ha (minpoly E a)
  rw [minpoly.aeval, map_zero] at heq
  have hsep : (minpoly E a).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hne : Polynomial.aeval a (Polynomial.derivative (minpoly E a)) ≠ 0 :=
    hsep.aeval_derivative_ne_zero (minpoly.aeval E a)
  have hθa : θ a = -s / Polynomial.aeval a (Polynomial.derivative (minpoly E a)) := by
    rw [eq_div_iff hne]; linear_combination -heq
  rw [hθa]
  exact div_mem (neg_mem hs) (aeval_mem_of_le (Derivations.le_relAlgClosure E) ha _)

theorem derivation_mapsTo_relAlgClosureAdjoin_of_tie (Lm : IntermediateField k Ω) (w : Ω) :
    ∀ θ : Derivation k Ω Ω, (∀ a ∈ Lm, θ a = 0) → θ w = 1 →
      ∀ h ∈ relAlgClosureAdjoin Lm {w}, θ h ∈ relAlgClosureAdjoin Lm {w} := by
  intro θ hθL hθw
  apply derivation_mapsTo_relAlgClosure θ
  intro c hc
  refine Derivations.le_relAlgClosure _ (derivation_mem_of_mem_adjoin θ ((Lm : Set Ω) ∪ {w})
    (IntermediateField.adjoin k ((Lm : Set Ω) ∪ {w})) (fun s hs => IntermediateField.subset_adjoin k _ hs)
    ?_ c hc)
  rintro s (hs | hs)
  · rw [hθL s hs]; exact zero_mem _
  · rw [Set.mem_singleton_iff.mp hs, hθw]; exact one_mem _

theorem derivation_mapsTo_frameFieldAlgClosure_of_residues (abar : Fin F.valueRank ⊕ Fin F.residueTrdeg → Ω) (habar : ∀ p, abar p ∈ frameFieldAlgClosure F) :
    ∀ θ : Derivation k Ω Ω,
      (∀ p, θ (Sum.elim F.valueCoord F.residueCoord p) = abar p * Sum.elim F.valueCoord (fun _ => (1 : Ω)) p) →
      ∀ h ∈ frameFieldAlgClosure F, θ h ∈ frameFieldAlgClosure F := by
  intro θ hθ
  apply derivation_mapsTo_relAlgClosure θ
  intro c hc
  have hK0 : (Set.range F.valueCoord ∪ Set.range F.residueCoord) ⊆ (frameFieldAlgClosure F : Set Ω) := fun s hs =>
    Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin k _ hs)
  refine derivation_mem_of_mem_adjoin θ _ (frameFieldAlgClosure F) hK0 ?_ c hc
  rintro s (⟨l, rfl⟩ | ⟨j, rfl⟩)
  · have := hθ (Sum.inl l); simp only [Sum.elim_inl] at this
    rw [this]; exact mul_mem (habar _) (hK0 (Or.inl ⟨l, rfl⟩))
  · have := hθ (Sum.inr j); simp only [Sum.elim_inr, mul_one] at this
    rw [this]; exact habar _

end L5

section Nat
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [CharZero Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

noncomputable abbrev valuationSpanX (F : MonomialFrame K) : Submodule ℚ ℝ := Submodule.span ℚ (Set.range fun i => addValReal (F.valueCoord i))

noncomputable def valuationCoordX (hF : F.IsMonomialFrame) (l : Fin F.valueRank) (γ : ℝ) : ℚ := by
  classical exact
  if h : γ ∈ valuationSpanX F then (Module.Basis.span hF.valueCoord_linearIndependent).repr ⟨γ, h⟩ l else 0

theorem divisibleValueGroup_le_valuationSpanX (hF : F.IsMonomialFrame) : divisibleValueGroup K ≤ valuationSpanX F := fun γ hγ => hF.valueCoord_span γ hγ

theorem valuationSpanX_le_divisibleValueGroup (hF : F.IsMonomialFrame) : valuationSpanX F ≤ divisibleValueGroup K :=
  Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact addValReal_x_mem_divisibleValueGroup hF i)

theorem valuationCoordX_add (hF : F.IsMonomialFrame) (l : Fin F.valueRank) {γ δ : ℝ} (hγ : γ ∈ valuationSpanX F) (hδ : δ ∈ valuationSpanX F) :
    valuationCoordX hF l (γ + δ) = valuationCoordX hF l γ + valuationCoordX hF l δ := by
  unfold valuationCoordX
  rw [dif_pos (add_mem hγ hδ), dif_pos hγ, dif_pos hδ,
    show (⟨γ + δ, add_mem hγ hδ⟩ : valuationSpanX F) = ⟨γ, hγ⟩ + ⟨δ, hδ⟩ from rfl, map_add,
    Finsupp.add_apply]

theorem valuationCoordX_neg (hF : F.IsMonomialFrame) (l : Fin F.valueRank) {γ : ℝ} (hγ : γ ∈ valuationSpanX F) :
    valuationCoordX hF l (-γ) = -valuationCoordX hF l γ := by
  unfold valuationCoordX
  rw [dif_pos (neg_mem hγ), dif_pos hγ, show (⟨-γ, neg_mem hγ⟩ : valuationSpanX F) = -⟨γ, hγ⟩ from rfl,
    map_neg, Finsupp.neg_apply]

theorem valuationCoordX_zero (hF : F.IsMonomialFrame) (l : Fin F.valueRank) : valuationCoordX hF l 0 = 0 := by
  unfold valuationCoordX
  rw [dif_pos (zero_mem _), show (⟨0, zero_mem _⟩ : valuationSpanX F) = 0 from rfl, map_zero,
    Finsupp.zero_apply]

theorem valuationCoordX_addValReal_x (hF : F.IsMonomialFrame) (l l' : Fin F.valueRank) :
    valuationCoordX hF l (addValReal (F.valueCoord l')) = if l' = l then 1 else 0 := by
  have hm : addValReal (F.valueCoord l') ∈ valuationSpanX F := Submodule.subset_span ⟨l', rfl⟩
  unfold valuationCoordX
  rw [dif_pos hm]
  have : (⟨addValReal (F.valueCoord l'), hm⟩ : valuationSpanX F) = Module.Basis.span hF.valueCoord_linearIndependent l' :=
    (Module.Basis.span_apply hF.valueCoord_linearIndependent l').symm
  rw [this, Module.Basis.repr_self, Finsupp.single_apply]

theorem derivation_sum_smul_apply {ι : Type*} (s : Finset ι) (co : ι → Ω) (θ : ι → Derivation k Ω Ω)
    (x : Ω) : (∑ p ∈ s, co p • θ p) x = ∑ p ∈ s, co p * θ p x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

noncomputable def natLogDerivXComb (hF : F.IsMonomialFrame) (c : TowerChart F T) (l : Fin F.valueRank) : Derivation k Ω Ω :=
  ∑ m, ((valuationCoordX hF l (c.toBaseChart.exponent m) : ℚ) : Ω) • basisDerivationExtension c (.inl m)

theorem norm_ratCast_le [CharZero k] (hset : IsCompletedAlgClosureSetup K) (q : ℚ) : ‖(q : Ω)‖ ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · have : (q : Ω) = algebraMap k Ω (q : k) := (map_ratCast (algebraMap k Ω) q).symm
    rw [this, hset.norm_algebraMap_eq_one _ (by exact_mod_cast hq)]

variable (hF : F.IsMonomialFrame) (hL10 : ChartDerivationLatticeBasis K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F)
  (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart)
include hF hL10 hL15 hB hT hc

theorem natLogDerivXComb_coord_inl (l m' : Fin F.valueRank) :
    natLogDerivXComb hF c l (c.monomial m') = ((valuationCoordX hF l (c.toBaseChart.exponent m') : ℚ) : Ω) * c.monomial m' := by
  unfold natLogDerivXComb
  rw [derivation_sum_smul_apply, Finset.sum_eq_single m']
  · rw [show c.monomial m' = c.coord (.inl m') from rfl, basisDerivationExtension_coord hL10 hL15 hB hT c hc, if_pos rfl]
    rfl
  · intro m _ hm
    rw [show c.monomial m' = c.coord (.inl m') from rfl, basisDerivationExtension_coord hL10 hL15 hB hT c hc,
      if_neg (by simpa using hm), mul_zero]
  · intro h; exact absurd (Finset.mem_univ m') h

theorem natLogDerivXComb_coord_inr (l : Fin F.valueRank) (e : Fin F.residueTrdeg ⊕ T.Index) : natLogDerivXComb hF c l (c.coord (.inr e)) = 0 := by
  unfold natLogDerivXComb
  rw [derivation_sum_smul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [basisDerivationExtension_coord hL10 hL15 hB hT c hc, if_neg (by simp), mul_zero]

theorem natLogDerivXComb_xpow (l : Fin F.valueRank) {γ : ℝ} (hγ : γ ∈ c.lattice) :
    natLogDerivXComb hF c l (F.valuePow γ) = ((valuationCoordX hF l γ : ℚ) : Ω) * F.valuePow γ := by
  have hW : ∀ {δ : ℝ}, δ ∈ c.lattice → δ ∈ valuationSpanX F := fun h => divisibleValueGroup_le_valuationSpanX hF (mem_divisibleValueGroup_of_mem_lat' c hc h)
  have hγ' : γ ∈ AddSubgroup.closure (Set.range c.toBaseChart.exponent) := hγ
  induction hγ' using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact natLogDerivXComb_coord_inl hF hL10 hL15 hB hT c hc l m
  | zero => rw [xpow_zero hF, Derivation.map_one_eq_zero, valuationCoordX_zero]; simp
  | add x y hx hy ihx ihy =>
    rw [hF.valuePow_add x (mem_divisibleValueGroup_of_mem_lat' c hc hx) y (mem_divisibleValueGroup_of_mem_lat' c hc hy), Derivation.leibniz,
      ihx hx, ihy hy, valuationCoordX_add hF l (hW hx) (hW hy)]
    simp only [smul_eq_mul, Rat.cast_add]; ring
  | neg x hx ih =>
    have hne := hF.valuePow_ne_zero x (mem_divisibleValueGroup_of_mem_lat' c hc hx)
    rw [xpow_neg hF (mem_divisibleValueGroup_of_mem_lat' c hc hx), Derivation.leibniz_inv, ih hx, valuationCoordX_neg hF l (hW hx)]
    simp only [smul_eq_mul, Rat.cast_neg]
    field_simp

theorem natLogDerivXComb_x (l l' : Fin F.valueRank) : natLogDerivXComb hF c l (F.valueCoord l') = if l = l' then F.valueCoord l else 0 := by
  have h0 := natLogDerivXComb_xpow hF hL10 hL15 hB hT c hc l (hc.isBaseChart.addValReal_valueCoord_mem_lattice l')
  rw [hF.valuePow_valueCoord l', valuationCoordX_addValReal_x] at h0
  rw [h0]
  by_cases h : l = l'
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]; simp

theorem natLogDerivXComb_t (l : Fin F.valueRank) (j : Fin F.residueTrdeg) : natLogDerivXComb hF c l (F.residueCoord j) = 0 :=
  natLogDerivXComb_coord_inr hF hL10 hL15 hB hT c hc l (.inl j)

theorem natLogDerivXComb_u (l : Fin F.valueRank) (p : T.Index) : natLogDerivXComb hF c l (c.normalizedCoord p) = 0 :=
  natLogDerivXComb_coord_inr hF hL10 hL15 hB hT c hc l (.inr p)

theorem basisDerivationExtension_t_x (j : Fin F.residueTrdeg) (l : Fin F.valueRank) : basisDerivationExtension c (.inr (.inl j)) (F.valueCoord l) = 0 := by
  have hle : IntermediateField.adjoin k (Set.range c.monomial) ≤ fieldOfConstants (basisDerivationExtension c (.inr (.inl j))) :=
    IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨m, rfl⟩
      show basisDerivationExtension c (.inr (.inl j)) (c.coord (.inl m)) = 0
      rw [basisDerivationExtension_coord hL10 hL15 hB hT c hc, if_neg (by simp)])
  exact hle (x_mem_adjoin_xp hF c hc l)

theorem natLogDerivXComb_mem_boundedDerivations (l : Fin F.valueRank) : natLogDerivXComb hF c l ∈ Derivations.boundedDerivations k Ω := by
  unfold natLogDerivXComb
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (basisDerivationExtension_mem_boundedDerivations_and_extends hL15 hT c _).1

theorem neg_eta_le_phi_natLogDerivXComb [CharZero k] (hset : IsCompletedAlgClosureSetup K) (hL14 : ChartDerivationsMonomialAndBounded K F) (η : ℝ)
    (hη : c.totalGap = (η : EReal)) (l : Fin F.valueRank) : ((-η : ℝ) : EReal) ≤ derivationOrder (natLogDerivXComb hF c l) := by
  have hb : ∀ m ∈ (Finset.univ : Finset (Fin F.valueRank)), DerivationOrderGeOn (⇑(basisDerivationExtension c (.inl m))) Set.univ (-η) :=
    fun m _ => coe_le_phi_iff_derivationOrderGeOn.mp
      ((AlgebraicSplitFrame.ofChart hF c hT hc hL10 hL14 hL15 hB η hη 0 (Nat.zero_le _)).θ_phi (.inl m))
  have h := DerivationOrderGeOn.sum_mul_left (Ω := Ω) Finset.univ
    (θ := fun m => ⇑(basisDerivationExtension c (.inl m))) (co := fun m => ((valuationCoordX hF l (c.toBaseChart.exponent m) : ℚ) : Ω))
    (S := Set.univ) (a := 0) (b := -η)
    (fun m _ => by rw [neg_zero, Real.exp_zero]; exact norm_ratCast_le hset _) hb
  rw [zero_add] at h
  refine coe_le_phi_iff_derivationOrderGeOn.mpr (h.congr fun x _ => ?_)
  unfold natLogDerivXComb
  rw [derivation_sum_smul_apply]
  simp [Finset.sum_apply]

noncomputable def BaseDualFrame.ofChart [CharZero k] (hset : IsCompletedAlgClosureSetup K) (hL14 : ChartDerivationsMonomialAndBounded K F) (η : ℝ)
    (hη : c.totalGap = (η : EReal)) : BaseDualFrame F where
  ξ := Sum.elim F.valueCoord F.residueCoord
  normalizer := Sum.elim F.valueCoord (fun _ => 1)
  θ := Sum.elim (natLogDerivXComb hF c) (fun j => basisDerivationExtension c (.inr (.inl j)))
  η := η
  normalizer_ne_zero := by
    rintro (l | j)
    · exact hF.valueCoord_ne_zero l
    · exact one_ne_zero
  nu_normalizer_le := by
    rintro (l | j)
    · exact le_rfl
    · show addVal (1 : Ω) ≤ addVal (F.residueCoord j)
      rw [nu_eq_neg_log_norm one_ne_zero, norm_one, Real.log_one, neg_zero]
      exact coe_le_nu_iff_norm_le.mpr (by rw [neg_zero, Real.exp_zero]; exact hF.norm_residueCoord_le_one j)
  θ_phi := by
    rintro (l | j)
    · exact neg_eta_le_phi_natLogDerivXComb hF hL10 hL15 hB hT c hc hset hL14 η hη l
    · exact (AlgebraicSplitFrame.ofChart hF c hT hc hL10 hL14 hL15 hB η hη 0 (Nat.zero_le _)).θ_phi _
  apply_coord_self := by
    rintro (l | j)
    · show natLogDerivXComb hF c l (F.valueCoord l) = F.valueCoord l
      rw [natLogDerivXComb_x hF hL10 hL15 hB hT c hc, if_pos rfl]
    · show basisDerivationExtension c (.inr (.inl j)) (c.coord (.inr (.inl j))) = 1
      rw [basisDerivationExtension_coord hL10 hL15 hB hT c hc, if_pos rfl]; rfl
  apply_coord_of_ne := by
    rintro (l | j) (l' | j') hne
    · show natLogDerivXComb hF c l (F.valueCoord l') = 0
      rw [natLogDerivXComb_x hF hL10 hL15 hB hT c hc, if_neg (fun h => hne (by rw [h]))]
    · exact natLogDerivXComb_t hF hL10 hL15 hB hT c hc l j'
    · exact basisDerivationExtension_t_x hF hL10 hL15 hB hT c hc j l'
    · show basisDerivationExtension c (.inr (.inl j)) (c.coord (.inr (.inl j'))) = 0
      rw [basisDerivationExtension_coord hL10 hL15 hB hT c hc, if_neg (fun h => hne (by simp_all))]
  ξ_eq := rfl
  normalizer_eq := rfl

omit hL10 in

theorem derivation_xpow_eq_zero_of_mem_valuationSpanX (Θ : Derivation k Ω Ω) (hx : ∀ l, Θ (F.valueCoord l) = 0) :
    ∀ γ ∈ valuationSpanX F, Θ (F.valuePow γ) = 0 := by
  intro γ hγ
  induction hγ using Submodule.span_induction with
  | mem x h => obtain ⟨l, rfl⟩ := h; rw [hF.valuePow_valueCoord]; exact hx l
  | zero => rw [xpow_zero hF]; exact Θ.map_one_eq_zero
  | add x y hx' hy' ihx ihy =>
    rw [hF.valuePow_add x (valuationSpanX_le_divisibleValueGroup hF hx') y (valuationSpanX_le_divisibleValueGroup hF hy'), Θ.leibniz, ihx, ihy]
    simp
  | smul a x hx' ih =>
    have hxG := valuationSpanX_le_divisibleValueGroup hF hx'
    have haG : a • x ∈ divisibleValueGroup K := (divisibleValueGroup K).smul_mem a hxG
    have hd : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_nz
    have hden : (a.den : ℕ) • (a • x) = (a.num : ℤ) • x := by
      rw [nsmul_eq_mul, zsmul_eq_mul, Rat.smul_def, Rat.cast_def]
      field_simp
    have hpow : F.valuePow (a • x) ^ a.den ∈ fieldOfConstants Θ := by
      rw [← xpow_nsmul hF haG, hden, xpow_zsmul hF hxG]
      exact zpow_mem (show F.valuePow x ∈ fieldOfConstants Θ from ih) _
    have := mem_relAlgClosure_of_pow a.den_pos hpow
    exact mem_fieldOfConstants_of_isAlgebraic Θ ((mem_relAlgClosure_iff _ _).mp this).isAlgebraic

theorem ext_boundedDerivations_of_eq_on_coords (θ θ' : Derivation k Ω Ω) (hθ : θ ∈ Derivations.boundedDerivations k Ω) (hθ' : θ' ∈ Derivations.boundedDerivations k Ω)
    (hx : ∀ l, θ (F.valueCoord l) = θ' (F.valueCoord l)) (ht : ∀ j, θ (F.residueCoord j) = θ' (F.residueCoord j))
    (hu : ∀ p, θ (c.normalizedCoord p) = θ' (c.normalizedCoord p)) : θ = θ' := by
  set Θ := θ - θ' with hΘdef
  have hxΘ : ∀ l, Θ (F.valueCoord l) = 0 := fun l => by simp [Θ, hx l]
  have hkill : ∀ a ∈ T.stageField F T.numBlocks, Θ a = 0 := derivation_eq_zero_on_L_of_coord hF hB hT.1 c hc le_rfl Θ (by
    rintro (m | j | p) _
    · exact derivation_xpow_eq_zero_of_mem_valuationSpanX hF hL15 hB hT c hc Θ hxΘ _ (divisibleValueGroup_le_valuationSpanX hF (hc.isBaseChart.exponent_mem m))
    · show Θ (F.residueCoord j) = 0; simp [Θ, ht j]
    · show Θ (c.normalizedCoord p) = 0; simp [Θ, hu p])
  have hΘ : Θ ∈ Derivations.boundedDerivations k Ω := sub_mem hθ hθ'
  have huniq := (hL15.2.2.1 T hT).1 (0 : Derivation k (T.stageField F T.numBlocks) Ω)
  have h1 : Θ = 0 := huniq.unique ⟨hΘ, fun a => by rw [hkill a a.2, Derivation.zero_apply]⟩
    ⟨zero_mem _, fun a => by rw [Derivation.zero_apply, Derivation.zero_apply]⟩
  exact sub_eq_zero.mp h1

end Nat

end Foliation.Curves.Local.ThickTowers
