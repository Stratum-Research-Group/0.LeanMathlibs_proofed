import Foliation.Curves.Local.ThickTowers.CorrectionTermOnData
import Foliation.AllRanks.Local.DenseTowers.StarFormulaCharts
import Foliation.Curves.Local.ThickTowers.DerivedChartFacts

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.AllRanks.Local.DenseTowers

open Curves.Local.ThickTowers
open Curves.Local.ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {D : Derivation k Ω Ω}

theorem blockEvalScaled_congr_above {T : BlockTower Ω} {d d' : T.Index → Ω × ℝ} {j : ℕ}
    (h : ∀ p : T.Index, j ≤ p.1.val → d p = d' p) (C : ℝ) {b : ℕ} (hb : j ≤ b) :
    blockEvalScaled F T d C b = blockEvalScaled F T d' C b := by
  funext z
  unfold blockEvalScaled
  split_ifs with hbJ
  · have : blockData T d ⟨b, hbJ⟩ = blockData T d' ⟨b, hbJ⟩ := by
      unfold blockData
      have e : ∀ t, d ⟨⟨b, hbJ⟩, t⟩ = d' ⟨⟨b, hbJ⟩, t⟩ := fun t => h _ hb
      simp only [e]
    rw [this]
  · rfl

theorem evalAlong_congr_above {T : BlockTower Ω} {d d' : T.Index → Ω × ℝ} {j : ℕ}
    (h : ∀ p : T.Index, j ≤ p.1.val → d p = d' p) (C : ℝ) (l : ℕ) :
    evalAlong F T d C j l = evalAlong F T d' C j l := by
  unfold evalAlong
  congr 1
  apply List.map_congr_left
  intro i _
  exact blockEvalScaled_congr_above h C (Nat.le_add_right j i)

def evResidual (A : AdaptedTowerData F D) (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) (Cr : A.tower.Index → ℝ)
    (d : A.tower.Index → Ω × ℝ) (b : ℕ) (q : A.tower.Index) : Ω :=
  evalAlong F A.tower d (Cr q) b A.tower.numBlocks (residualElt A R0 E q)

def gTermOfData (A : AdaptedTowerData F D) (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) (Cr : A.tower.Index → ℝ)
    (p : A.tower.Index) (d : A.tower.Index → Ω × ℝ) : Ω :=
  F.valuePow (-(d p).2) * (nextOfFamily F A.tower A.blockConst A.φ' (centreDifference R0 d) p + evResidual A R0 E Cr d p.1.val p
    - ∑ s ∈ yIndicesBelow A p.1.val, dualCoordDerivation R0 s (centreDifference R0 d p) * evResidual A R0 E Cr d p.1.val s
    - removeYComponents A R0 E (centreDifference R0 d p)
    - ∑ s ∈ yIndicesBelow A p.1.val, dualCoordDerivation R0 s (centreDifference R0 d p) * nextOfFamily F A.tower A.blockConst A.φ' (chartRemainder R0) s)

theorem gTermOfData_dependsOnlyAbove (A : AdaptedTowerData F D) (R0 : TowerChart F A.tower) (E : Derivation k Ω Ω) (Cr : A.tower.Index → ℝ)
    (p : A.tower.Index) : DependsOnlyAbove p.1.val (gTermOfData A R0 E Cr p) := by
  intro d d' h
  have hp : d p = d' p := h p le_rfl
  have ha : centreDifference R0 d p = centreDifference R0 d' p := by simp only [centreDifference, hp]
  have hn : nextOfFamily F A.tower A.blockConst A.φ' (centreDifference R0 d) p = nextOfFamily F A.tower A.blockConst A.φ' (centreDifference R0 d') p := by
    have hs : ∀ s : Fin (A.tower.blockLen p.1), centreDifference R0 d ⟨p.1, s⟩ = centreDifference R0 d' ⟨p.1, s⟩ := fun s => by
      simp only [centreDifference, h ⟨p.1, s⟩ le_rfl]
    unfold nextOfFamily
    split_ifs
    · exact hs _
    · exact sum_congr rfl fun s _ => by rw [hs s]
  have he : ∀ q, evResidual A R0 E Cr d p.1.val q = evResidual A R0 E Cr d' p.1.val q := fun q => by
    simp only [evResidual]; rw [evalAlong_congr_above h]
  simp only [gTermOfData, hp, ha, hn, he]

theorem evResidual_eq (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (A : AdaptedTowerData F D) (R0 R : TowerChart F A.tower)
    (hR : R.IsTowerChart) (E : Derivation k Ω Ω) (Cr : A.tower.Index → ℝ)
    (hQ10 : ∀ q : A.tower.Index, A.tieLength ≤ q.1.val → Cr q ∈ R.lattice ∧ ∀ l ≤ A.tower.numBlocks,
      F.valuePow (Cr q) * evalAlong F A.tower R.dataPairs (Cr q) l A.tower.numBlocks (residualElt A R0 E q) ∈ R.stageRing l)
    {b : ℕ} (hb : b ≤ A.tower.numBlocks) (q : A.tower.Index) (hq : A.tieLength ≤ q.1.val) :
    evResidual A R0 E Cr R.dataPairs b q = R.evalFrom b (residualElt A R0 E q) :=
  evalAlong_dat_eq_evalFrom_of_xpow_mul_mem_R hStd.2 hC.eval_dynamic A.maxThick.1 R hR le_rfl (hQ10 q hq).1 hb
    (fun j' _ hj' => (hQ10 q hq).2 j' hj')

theorem gTermOfData_eq_starFormula (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (A : AdaptedTowerData F D) (R0 R : TowerChart F A.tower)
    (hR : R.IsTowerChart) (E : Derivation k Ω Ω) (κ : A.tower.Index → Ω) (Cr : A.tower.Index → ℝ)
    (hQ10 : ∀ q : A.tower.Index, A.tieLength ≤ q.1.val → Cr q ∈ R.lattice ∧ ∀ l ≤ A.tower.numBlocks,
      F.valuePow (Cr q) * evalAlong F A.tower R.dataPairs (Cr q) l A.tower.numBlocks (residualElt A R0 E q) ∈ R.stageRing l)
    (b : Fin A.tower.numBlocks) (hib : A.tieLength ≤ b.val) (t : Fin (A.tower.blockLen b)) :
    gTermOfData A R0 E Cr ⟨b, t⟩ R.dataPairs = (starBlockData A R0 R E κ b).constantPart F.valuePow t := by
  have h1 := evResidual_eq hStd hC A R0 R hR E Cr hQ10 b.isLt.le
  have hsum : ∑ s ∈ yIndicesBelow A b.val, dualCoordDerivation R0 s (centreDifference R0 R.dataPairs ⟨b, t⟩) * evResidual A R0 E Cr R.dataPairs b.val s =
      ∑ s ∈ yIndicesBelow A b.val, dualCoordDerivation R0 s (centreDifference R0 R.dataPairs ⟨b, t⟩) * R.evalFrom b (residualElt A R0 E s) :=
    sum_congr rfl fun s hs => by
      rw [h1 s (mem_filter.mp (mem_filter.mp hs).1).2]
  simp only [gTermOfData]
  rw [h1 ⟨b, t⟩ hib, hsum]
  rfl

theorem gTermOfData_mem_level (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hD : ChartDerivedFacts K F)
    (A : AdaptedTowerData F D) (R0 R : TowerChart F A.tower) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart)
    (E : Derivation k Ω Ω) (hEL : ∀ a ∈ A.tieField, E a ∈ A.tieField) (Cr : A.tower.Index → ℝ)
    (hQ10 : ∀ q : A.tower.Index, A.tieLength ≤ q.1.val → Cr q ∈ R.lattice ∧ ∀ l ≤ A.tower.numBlocks,
      F.valuePow (Cr q) * evalAlong F A.tower R.dataPairs (Cr q) l A.tower.numBlocks (residualElt A R0 E q) ∈ R.stageRing l)
    (p : A.tower.Index) (hp : A.tieLength ≤ p.1.val) : gTermOfData A R0 E Cr p R.dataPairs ∈ A.tower.stageField F p.1 := by
  have hF := hStd.2
  have hB := hO.tower_basic_facts
  have hT := A.maxThick
  set b := p.1.val with hbdef
  have hbJ : b ≤ A.tower.numBlocks := p.1.isLt.le
  have hLb : ∀ q : A.tower.Index, q.1.val ≤ b → R.center q ∈ A.tower.stageField F b ∧ R0.center q ∈ A.tower.stageField F b := fun q hq =>
    ⟨A.tower.L_mono F hq (hB.2.2.2.2 A.tower hT.1 R hR q).1, A.tower.L_mono F hq (hB.2.2.2.2 A.tower hT.1 R0 hR0 q).1⟩
  have hap : centreDifference R0 R.dataPairs p ∈ A.tower.stageField F b := sub_mem (hLb p le_rfl).1 (hLb p le_rfl).2

  have hev : ∀ q : A.tower.Index, A.tieLength ≤ q.1.val → evResidual A R0 E Cr R.dataPairs b q ∈ A.tower.stageField F b := fun q hq => by
    have hCq := (hQ10 q hq).1
    have hCG : Cr q ∈ divisibleValueGroup K := mem_divisibleValueGroup_of_mem_lat' R hR hCq
    have h1 := (mem_L_and_norm_le_one_of_mem_chart_R hC.truncations_regularLocal hT.1 R hR hbJ ((hQ10 q hq).2 b hbJ)).1
    have e : evResidual A R0 E Cr R.dataPairs b q =
        F.valuePow (-Cr q) * (F.valuePow (Cr q) * evalAlong F A.tower R.dataPairs (Cr q) b A.tower.numBlocks (residualElt A R0 E q)) := by
      rw [← mul_assoc, frame_xpow_neg_mul_xpow hF hCG, one_mul]; rfl
    rw [e]
    exact mul_mem (frame_xpow_mem_L hB hT.1 (neg_mem hCG) b) h1

  have hlam : ∀ s ∈ yIndicesBelow A b, dualCoordDerivation R0 s (centreDifference R0 R.dataPairs p) ∈ A.tower.stageField F b := fun s hs => by
    have hsb : s.1.val < b := (mem_filter.mp hs).2
    have hapJ : centreDifference R0 R.dataPairs p ∈ A.tower.stageField F A.tower.numBlocks := A.tower.L_mono F hbJ hap
    rw [dualCoordDerivation_apply, (basisDerivationExtension_mem_boundedDerivations_and_extends hO.maxThickTower_facts hT R0 (.inr (.inr s))).2 ⟨_, hapJ⟩]
    refine mul_mem (frame_xpow_mem_L hB hT.1 (neg_mem (hR0.isBlockData s.1 s.2).2.1) b) ?_
    exact ((hD.basisDerivation_preserves_level A.tower hT.1 R0 hR0 b hbJ (.inr (.inr s)) ⟨_, hapJ⟩).1
      (show BasisIndexAtLevel F A.tower b (.inr (.inr s)) from hsb)).1 hap

  have hpar : removeYComponents A R0 E (centreDifference R0 R.dataPairs p) ∈ A.tower.stageField F b := by
    have := removeYComponents_mapsTo_level hStd hC hO A R0 hR0 E hEL (b - A.tieLength) (by omega)
    have e : A.tieLength + (b - A.tieLength) = b := by omega
    rw [e] at this
    exact this _ hap

  have hy0 : ∀ q : A.tower.Index, q.1.val < b → chartRemainder R0 q ∈ A.tower.stageField F b := fun q hq =>
    sub_mem (A.tower.L_mono F (Nat.succ_le_of_lt hq) (A.tower.y_mem_L_succ F q.1 q.2)) (hLb q hq.le).2
  have hnA : nextOfFamily F A.tower A.blockConst A.φ' (centreDifference R0 R.dataPairs) p ∈ A.tower.stageField F b :=
    nextOfFamily_mem hF A.tower A.blockConst A.φ' (centreDifference R0 R.dataPairs) p _ (A.tower.L_mono F (Nat.zero_le _))
      (fun s => sub_mem (hLb ⟨p.1, s⟩ le_rfl).1 (hLb ⟨p.1, s⟩ le_rfl).2) (fun s => A.blockConst_mem ⟨p.1, s⟩ hp)
  have hn0 : ∀ s ∈ yIndicesBelow A b, nextOfFamily F A.tower A.blockConst A.φ' (chartRemainder R0) s ∈ A.tower.stageField F b := fun s hs => by
    have hsb : s.1.val < b := (mem_filter.mp hs).2
    have hsi : A.tieLength ≤ s.1.val := (mem_filter.mp (mem_filter.mp hs).1).2
    exact nextOfFamily_mem hF A.tower A.blockConst A.φ' (chartRemainder R0) s _ (A.tower.L_mono F (Nat.zero_le _))
      (fun s' => hy0 ⟨s.1, s'⟩ hsb) (fun s' => A.blockConst_mem ⟨s.1, s'⟩ hsi)
  have hρ : (R.dataPairs p).2 ∈ divisibleValueGroup K := (hR.isBlockData p.1 p.2).2.1
  refine mul_mem (frame_xpow_mem_L hB hT.1 (neg_mem hρ) b) ?_
  refine sub_mem (sub_mem (sub_mem (add_mem hnA (hev p hp)) ?_) hpar) ?_
  · exact sum_mem fun s hs => mul_mem (hlam s hs) (hev s (mem_filter.mp (mem_filter.mp hs).1).2)
  · exact sum_mem fun s hs => mul_mem (hlam s hs) (hn0 s hs)

theorem mem_nuGtSubgroup {c : ℝ} {z : Ω} : z ∈ nuGtAddSubgroup Ω c ↔ ((c : ℝ) : EReal) < addVal z := coe_lt_nu_iff_norm_lt.symm

theorem xpowChartRing_mem_nuGtSubgroup (hF : F.IsMonomialFrame) (hC : ChartFacts K F) {T : BlockTower Ω} (hT : T.IsBlockTower F)
    (R : TowerChart F T) (hR : R.IsTowerChart) {N c : ℝ} (hN : N ∈ divisibleValueGroup K) (hcN : c < N) {z : Ω}
    (hz : z ∈ monomialMulSet F.valuePow (R.stageRing T.numBlocks).toSubring N) : z ∈ nuGtAddSubgroup Ω c := by
  obtain ⟨r, hr, rfl⟩ := hz
  have hr1 : ‖r‖ ≤ 1 := (mem_L_and_norm_le_one_of_mem_chart_R hC.truncations_regularLocal hT R hR le_rfl hr).2
  show ‖F.valuePow N * r‖ < Real.exp (-c)
  rw [norm_mul, Curves.Local.ThickTowers.norm_xpow hF hN]
  calc Real.exp (-N) * ‖r‖ ≤ Real.exp (-N) * 1 := mul_le_mul_of_nonneg_left hr1 (Real.exp_pos _).le
    _ = Real.exp (-N) := mul_one _
    _ < Real.exp (-c) := Real.exp_lt_exp.mpr (by linarith)

theorem xpow_mul_mem_nuGtSubgroup (hF : F.IsMonomialFrame) {e c : ℝ} (he : e ∈ divisibleValueGroup K) (hce : c ≤ e) {u : Ω}
    (hu : ‖u‖ < 1) : F.valuePow e * u ∈ nuGtAddSubgroup Ω c := by
  show ‖F.valuePow e * u‖ < Real.exp (-c)
  rw [norm_mul, Curves.Local.ThickTowers.norm_xpow hF he]
  calc Real.exp (-e) * ‖u‖ < Real.exp (-e) * 1 := mul_lt_mul_of_pos_left hu (Real.exp_pos _)
    _ = Real.exp (-e) := mul_one _
    _ ≤ Real.exp (-c) := Real.exp_le_exp.mpr (by linarith)

theorem norm_chartCoord_lt_one (hF : F.IsMonomialFrame) {T : BlockTower Ω} (R : TowerChart F T) (hR : R.IsTowerChart) (p : T.Index) :
    ‖R.normalizedCoord p‖ < 1 := by
  have hγ : R.radius p ∈ divisibleValueGroup K := (hR.isBlockData p.1 p.2).2.1
  have hlt : ‖T.generator p.1 p.2 - R.center p‖ < Real.exp (-R.radius p) := coe_lt_nu_iff_norm_lt.mp (hR.isBlockData p.1 p.2).2.2
  rw [TowerChart.normalizedCoord, norm_div, Curves.Local.ThickTowers.norm_xpow hF hγ, div_lt_one (Real.exp_pos _)]
  exact hlt

theorem gTerm_eq_zero_or_lt_nu (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hD : ChartDerivedFacts K F)
    (A : AdaptedTowerData F D) (R0 R : TowerChart F A.tower) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart)
    {η₀ μ : ℝ} (hη : R0.totalGap = (η₀ : EReal)) (hμ : 0 < μ) (hημ : η₀ < μ / 10)
    (E : Derivation k Ω Ω) (hEtop : ∀ a ∈ A.topField, E a ∈ A.topField)
    (hφE : ((A.φ' : ℝ) : EReal) ≤ derivationOrder E)
    (κ : A.tower.Index → Ω)
    (hκ : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → E (F.valuePow (R.radius p)) = κ p * F.valuePow (R.radius p))
    (hlat : R0.lattice ≤ R.lattice) (hkap : R0.residueField ≤ R.residueField)
    (Np N' : A.tower.Index → ℝ) (hNp : ∀ p, Np p ∈ R.lattice) (hN' : ∀ p, N' p ∈ R.lattice)
    (hQ2 : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → ∀ p' : A.tower.Index, p.1.val ≤ p'.1.val →
      F.valuePow (-Np p) * basisDerivationExtension R0 (.inr (.inr p')) (residualElt A R0 E p) ∈ R.stageRing A.tower.numBlocks)
    (hQ2b : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val →
      A.tower.breadthAt F p + ((A.φ' + μ - 2 * η₀ : ℝ) : EReal) < ((Np p : ℝ) : EReal))
    (hQ3 : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → residualElt A R0 E p ∈ R.ringLocalizedMonomial A.tower.numBlocks)
    (hQ9a : ∀ p : A.tower.Index, R.center p - R0.center p ∈ monomialMulSet F.valuePow (R.stageRing p.1.val).toSubring (N' p))
    (hQ9r : ∀ p : A.tower.Index, F.valuePow (R.radius p - R0.radius p) ∈ R.stageRing 0)
    (hQ9n : ∀ p : A.tower.Index, F.valuePow (N' p - R0.radius p) ∈ R.stageRing 0)
    (hQ9b : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.tower.breadthAt F p - (η₀ : EReal) < ((N' p : ℝ) : EReal))
    (hc : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p ≠ 0 →
      ((A.tower.blockLen p.1 : ℝ) - (p.2.val : ℝ)) * A.φ' ∈ R.lattice)
    (b : Fin A.tower.numBlocks) (hib : A.tieLength ≤ b.val) (t : Fin (A.tower.blockLen b))
    (hCv : ((A.φ' : ℝ) : EReal) < addVal ((starBlockData A R0 R E κ b).companionPart F.valuePow t))
    (hκv : ((A.φ' : ℝ) : EReal) < addVal (κ ⟨b, t⟩ * R.normalizedCoord ⟨b, t⟩)) :
    (starBlockData A R0 R E κ b).constantPart F.valuePow t ≠ 0 → A.φ' < addValReal ((starBlockData A R0 R E κ b).constantPart F.valuePow t) := by
  have hF := hStd.2
  obtain ⟨e0, es, hstar, h0, h0L, h0b, hs⟩ := starFormula_chart hStd hC hO hD A R0 R hR0 hR hη hμ hημ E hEtop κ hκ
    hlat hkap Np N' hNp hN' hQ2 hQ2b hQ3 hQ9a hQ9r hQ9n hQ9b hc b hib t
  have hv := (nu_derivation_chartCoord_bound hStd A R hR E hφE ⟨b, t⟩).2.2
  have hG : (starBlockData A R0 R E κ b).constantPart F.valuePow t = E (R.normalizedCoord ⟨b, t⟩) - (starBlockData A R0 R E κ b).companionPart F.valuePow t
      + κ ⟨b, t⟩ * R.normalizedCoord ⟨b, t⟩ - (e0 + ∑ s ∈ yIndicesBelow A b, es s) := by
    rw [hstar]; ring
  have hmem : (starBlockData A R0 R E κ b).constantPart F.valuePow t ∈ nuGtAddSubgroup Ω A.φ' := by
    rw [hG]
    refine sub_mem (add_mem (sub_mem (mem_nuGtSubgroup.mpr hv) (mem_nuGtSubgroup.mpr hCv)) (mem_nuGtSubgroup.mpr hκv)) ?_
    refine add_mem (xpowChartRing_mem_nuGtSubgroup hF hC A.maxThick.1 R hR (mem_divisibleValueGroup_of_mem_lat' R hR h0L) (by linarith) h0) ?_
    refine sum_mem fun s hsS => ?_
    obtain ⟨h1, h2, h3⟩ := hs s hsS
    exact xpowChartRing_mem_nuGtSubgroup hF hC A.maxThick.1 R hR (mem_divisibleValueGroup_of_mem_lat' R hR h2) (by linarith) h1
  intro hG0
  have := mem_nuGtSubgroup.mp hmem
  rw [nu_eq_addValReal hG0] at this
  exact EReal.coe_lt_coe_iff.mp this

theorem lt_nu_cTerm (hStd : IsStandardFramedSetup K F) (hO : DifferentialFormFacts K F) (A : AdaptedTowerData F D) (R0 R : TowerChart F A.tower)
    (hR : R.IsTowerChart) (E : Derivation k Ω Ω) (κ : A.tower.Index → Ω) (b : Fin A.tower.numBlocks) (hib : A.tieLength ≤ b.val)
    (hpat1 : ∀ (t' : Fin (A.tower.blockLen b)) (h : t'.val + 1 < A.tower.blockLen b),
      A.φ' ≤ R.radius ⟨b, ⟨t'.val + 1, h⟩⟩ - R.radius ⟨b, t'⟩)
    (hpat2 : ∀ s t' : Fin (A.tower.blockLen b), ¬ t'.val + 1 < A.tower.blockLen b → A.blockConst ⟨b, s⟩ ≠ 0 →
      A.φ' ≤ ((A.tower.blockLen b : ℝ) - ((s : ℕ) : ℝ)) * A.φ' + R.radius ⟨b, s⟩ - R.radius ⟨b, t'⟩)
    (t : Fin (A.tower.blockLen b)) :
    ((A.φ' : ℝ) : EReal) < addVal ((starBlockData A R0 R E κ b).companionPart F.valuePow t) := by
  have hF := hStd.2
  have hρ : ∀ t' : Fin (A.tower.blockLen b), R.radius ⟨b, t'⟩ ∈ divisibleValueGroup K := fun t' => (hR.isBlockData b t').2.1
  have hu : ∀ t' : Fin (A.tower.blockLen b), (starBlockData A R0 R E κ b).rescaledCoord F.valuePow t' = R.normalizedCoord ⟨b, t'⟩ :=
    fun t' => starBlockData_coord A R0 R E κ b hF hR t'
  have hCeq : (starBlockData A R0 R E κ b).companionPart F.valuePow t = companionPartOf F.valuePow A.φ' (fun s => A.blockConst ⟨b, s⟩)
      (fun s => R.radius ⟨b, s⟩) (fun s => R.normalizedCoord ⟨b, s⟩) t := by
    show companionPartOf F.valuePow A.φ' (fun s => A.blockConst ⟨b, s⟩) (fun s => R.radius ⟨b, s⟩)
      ((starBlockData A R0 R E κ b).rescaledCoord F.valuePow) t = _
    congr 1; funext s; exact hu s
  apply mem_nuGtSubgroup.mp
  rw [hCeq]
  simp only [companionPartOf]
  split_ifs with h
  · exact xpow_mul_mem_nuGtSubgroup hF (sub_mem (hρ _) (hρ _)) (hpat1 t h) (norm_chartCoord_lt_one hF R hR _)
  · refine sum_mem fun s _ => ?_
    by_cases h0 : A.blockConst ⟨b, s⟩ = 0
    · rw [h0, zero_mul, zero_mul]; exact zero_mem _
    · obtain ⟨hκ0, hexp⟩ := A.blockConst_mem ⟨b, s⟩ hib
      have hn1 : ‖A.blockConst ⟨b, s⟩‖ = 1 := hO.residueField_monomial_facts.1 _ hκ0 h0
      have hexpG : ((A.tower.blockLen b : ℝ) - ((s : ℕ) : ℝ)) * A.φ' + R.radius ⟨b, s⟩ - R.radius ⟨b, t⟩ ∈ divisibleValueGroup K :=
        sub_mem (add_mem (hexp h0) (hρ s)) (hρ t)
      have hm := xpow_mul_mem_nuGtSubgroup hF hexpG (hpat2 s t h h0) (norm_chartCoord_lt_one hF R hR ⟨b, s⟩)
      rw [mul_assoc]
      show ‖A.blockConst ⟨b, s⟩ * _‖ < _
      rw [norm_mul, hn1, one_mul]
      exact hm

theorem lt_nu_kappa_mul_chartCoord (hF : F.IsMonomialFrame) {T : BlockTower Ω} (R : TowerChart F T) (hR : R.IsTowerChart) (p : T.Index)
    {φ' : ℝ} {κ : Ω} (hκ : κ = 0 ∨ (φ' = 0 ∧ ‖κ‖ ≤ 1)) : ((φ' : ℝ) : EReal) < addVal (κ * R.normalizedCoord p) := by
  apply mem_nuGtSubgroup.mp
  rcases hκ with h | ⟨h1, h2⟩
  · rw [h, zero_mul]; exact zero_mem _
  · show ‖κ * R.normalizedCoord p‖ < Real.exp (-φ')
    rw [h1, neg_zero, Real.exp_zero, norm_mul]
    calc ‖κ‖ * ‖R.normalizedCoord p‖ ≤ 1 * ‖R.normalizedCoord p‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖R.normalizedCoord p‖ := one_mul _
      _ < 1 := norm_chartCoord_lt_one hF R hR p

theorem gTermOfData_value (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hD : ChartDerivedFacts K F)
    (A : AdaptedTowerData F D) (R0 R : TowerChart F A.tower) (hR0 : R0.IsTowerChart) (hR : R.IsTowerChart)
    {η₀ μ : ℝ} (hη : R0.totalGap = (η₀ : EReal)) (hμ : 0 < μ) (hημ : η₀ < μ / 10)
    (E : Derivation k Ω Ω) (hEtop : ∀ a ∈ A.topField, E a ∈ A.topField)
    (hφE : ((A.φ' : ℝ) : EReal) ≤ derivationOrder E)
    (κ : A.tower.Index → Ω)
    (hκ : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → E (F.valuePow (R.radius p)) = κ p * F.valuePow (R.radius p))
    (hκcase : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → κ p = 0 ∨ (A.φ' = 0 ∧ ‖κ p‖ ≤ 1))
    (hlat : R0.lattice ≤ R.lattice) (hkap : R0.residueField ≤ R.residueField)
    (Np N' : A.tower.Index → ℝ) (hNp : ∀ p, Np p ∈ R.lattice) (hN' : ∀ p, N' p ∈ R.lattice)
    (hQ2 : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → ∀ p' : A.tower.Index, p.1.val ≤ p'.1.val →
      F.valuePow (-Np p) * basisDerivationExtension R0 (.inr (.inr p')) (residualElt A R0 E p) ∈ R.stageRing A.tower.numBlocks)
    (hQ2b : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val →
      A.tower.breadthAt F p + ((A.φ' + μ - 2 * η₀ : ℝ) : EReal) < ((Np p : ℝ) : EReal))
    (hQ3 : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → residualElt A R0 E p ∈ R.ringLocalizedMonomial A.tower.numBlocks)
    (hQ9a : ∀ p : A.tower.Index, R.center p - R0.center p ∈ monomialMulSet F.valuePow (R.stageRing p.1.val).toSubring (N' p))
    (hQ9r : ∀ p : A.tower.Index, F.valuePow (R.radius p - R0.radius p) ∈ R.stageRing 0)
    (hQ9n : ∀ p : A.tower.Index, F.valuePow (N' p - R0.radius p) ∈ R.stageRing 0)
    (hQ9b : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.tower.breadthAt F p - (η₀ : EReal) < ((N' p : ℝ) : EReal))
    (hc : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p ≠ 0 →
      ((A.tower.blockLen p.1 : ℝ) - (p.2.val : ℝ)) * A.φ' ∈ R.lattice)
    (Cr : A.tower.Index → ℝ)
    (hQ10 : ∀ q : A.tower.Index, A.tieLength ≤ q.1.val → Cr q ∈ R.lattice ∧ ∀ l ≤ A.tower.numBlocks,
      F.valuePow (Cr q) * evalAlong F A.tower R.dataPairs (Cr q) l A.tower.numBlocks (residualElt A R0 E q) ∈ R.stageRing l)
    (hpat1 : ∀ b : Fin A.tower.numBlocks, A.tieLength ≤ b.val → ∀ (t' : Fin (A.tower.blockLen b)) (h : t'.val + 1 < A.tower.blockLen b),
      A.φ' ≤ R.radius ⟨b, ⟨t'.val + 1, h⟩⟩ - R.radius ⟨b, t'⟩)
    (hpat2 : ∀ b : Fin A.tower.numBlocks, A.tieLength ≤ b.val → ∀ s t' : Fin (A.tower.blockLen b), ¬ t'.val + 1 < A.tower.blockLen b →
      A.blockConst ⟨b, s⟩ ≠ 0 → A.φ' ≤ ((A.tower.blockLen b : ℝ) - ((s : ℕ) : ℝ)) * A.φ' + R.radius ⟨b, s⟩ - R.radius ⟨b, t'⟩) :
    ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → gTermOfData A R0 E Cr p R.dataPairs ≠ 0 → A.φ' < addValReal (gTermOfData A R0 E Cr p R.dataPairs) := by
  rintro ⟨b, t⟩ hp
  rw [gTermOfData_eq_starFormula hStd hC A R0 R hR E κ Cr hQ10 b hp t]
  exact gTerm_eq_zero_or_lt_nu hStd hC hO hD A R0 R hR0 hR hη hμ hημ E hEtop hφE κ hκ hlat hkap Np N' hNp hN' hQ2 hQ2b hQ3
    hQ9a hQ9r hQ9n hQ9b hc b hp t (lt_nu_cTerm hStd hO A R0 R hR E κ b hp (hpat1 b hp) (hpat2 b hp) t)
    (lt_nu_kappa_mul_chartCoord hStd.2 R hR _ (hκcase _ hp))

end

end Foliation.AllRanks.Local.DenseTowers
