import Foliation.CodimOne.CurvesInputs.LiftedMonomialsInSetting
import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.chart_R_le_succ (c : TowerChart S.frame S.extendedTower) (j : ℕ) : c.stageRing j ≤ c.stageRing (j + 1) := by
  intro x hx
  rw [TowerChart.stageRing]
  split_ifs
  · exact Local.Derivations.subset_henselizationIn' _ (Or.inl hx)
  · exact hx

theorem _root_.Foliation.CodimOne.CurvesInputs.chart_R_mono (c : TowerChart S.frame S.extendedTower) {j j' : ℕ} (h : j ≤ j') : c.stageRing j ≤ c.stageRing j' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (CodimOne.CurvesInputs.chart_R_le_succ c _)

theorem _root_.Foliation.CodimOne.CurvesInputs.chart_topRing_subset_normLeOneIn_isDominatedHenselianSubring_isIntegrallyClosed (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) :
    (c.stageRing S.extendedTower.numBlocks : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) ∧ IsDominatedHenselianSubring (c.stageRing S.extendedTower.numBlocks) ∧ IsIntegrallyClosed (c.stageRing S.extendedTower.numBlocks) := by
  have ht := hS.extendedTower_spec
  obtain ⟨hsub, hH, -, -, -, -, hic, -⟩ := (h7 S.extendedTower ht.2.2.2.2.2.1 c hc).2 S.extendedTower.numBlocks le_rfl
  rw [ht.2.2.2.2.2.2] at hsub
  exact ⟨hsub, hH, hic⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {a : Ω}
    (ha : a ∈ c.stageRing S.extendedTower.numBlocks) : a ∈ algClosureInCompletion S.residueField :=
  ((CodimOne.CurvesInputs.chart_topRing_subset_normLeOneIn_isDominatedHenselianSubring_isIntegrallyClosed hS h7 c hc).1 ha).1

theorem _root_.Foliation.CodimOne.CurvesInputs.up_mem_chartRing_of_coefficientFieldLifts (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {a : Ω} (ha : a ∈ c.stageRing S.extendedTower.numBlocks) : S.residueEvalInv a ∈ S.chartRing c := by
  have := up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 (CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc ha)
  exact ⟨this.1, by rw [this.2]; exact ha⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.chartRing_subset_R' (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : S.chartRing c ⊆ S.chartScaledHenselization c M :=
  fun _ h => subset_henselizationIn_ringPart _ _ _ (Or.inl h)

theorem _root_.Foliation.CodimOne.CurvesInputs.omega_mem_R' (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (i : Fin S.dim) : S.scaledParam M i ∈ S.chartScaledHenselization c M :=
  subset_henselizationIn_ringPart _ _ _ (Or.inr ⟨i, rfl⟩)

theorem _root_.Foliation.CodimOne.CurvesInputs.up_mem_R (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) {a : Ω} (ha : a ∈ c.stageRing S.extendedTower.numBlocks) : S.residueEvalInv a ∈ S.chartScaledHenselization c M :=
  CodimOne.CurvesInputs.chartRing_subset_R' c M (CodimOne.CurvesInputs.up_mem_chartRing_of_coefficientFieldLifts h1 hS h7 hc ha)

theorem _root_.Foliation.CodimOne.CurvesInputs.X_mem_R_of_xpow_mem_chart_baseRing (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) {a : ℝ} (ha : S.frame.valuePow a ∈ c.stageRing 0) : S.liftedMonomial a ∈ S.chartScaledHenselization c M :=
  CodimOne.CurvesInputs.up_mem_R h1 hS h7 hc M (CodimOne.CurvesInputs.chart_R_mono c (Nat.zero_le _) ha)

theorem _root_.Foliation.CodimOne.CurvesInputs.chartMonomialCoord_mem_R (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) (i : Fin S.frame.valueRank) : S.chartMonomialCoord c i ∈ S.chartScaledHenselization c M := by
  refine CodimOne.CurvesInputs.X_mem_R_of_xpow_mem_chart_baseRing h1 hS h7 hc M ?_
  show c.toBaseChart.monomial i ∈ c.toBaseChart.baseRing
  exact Local.Derivations.subset_henselizationIn' _ (Or.inr ⟨i, rfl⟩)

theorem _root_.Foliation.CodimOne.CurvesInputs.chart_u_mem_topRing (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) : c.normalizedCoord p ∈ c.stageRing S.extendedTower.numBlocks := by
  have h : c.normalizedCoord p ∈ c.stageRing (p.1.val + 1) := by
    rw [TowerChart.stageRing, dif_pos p.1.2]
    exact Local.Derivations.subset_henselizationIn' _ (Or.inr ⟨p.2, rfl⟩)
  exact CodimOne.CurvesInputs.chart_R_mono c p.1.2 h

theorem _root_.Foliation.CodimOne.CurvesInputs.R_le_Osh (hS : S.IsStandardRings) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) : S.chartScaledHenselization c M ≤ S.strictHenselization := by
  intro x hx
  have h1 : x ∈ S.valuationRingScaledHenselization M := (hD5 c hc M hM).1 hx
  have h2 : x ∈ S.valuationRingPreimage := (hL2.2.2.2.2.2.2 M (fun i => (hM i).1)).2.1.1 h1
  have : x ∈ (S.valuationRingPreimage : Set E) := h2
  rw [coe_Oc_eq_norm_ev_le_one_of_isStdRg hS] at this
  exact this.1

theorem _root_.Foliation.CodimOne.CurvesInputs.norm_ev_le_one_of_mem_R (hS : S.IsStandardRings) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) {x : E} (hx : x ∈ S.chartScaledHenselization c M) :
    ‖S.residueEval x‖ ≤ 1 := by
  have h1 : x ∈ S.valuationRingScaledHenselization M := (hD5 c hc M hM).1 hx
  have h2 : x ∈ S.valuationRingPreimage := (hL2.2.2.2.2.2.2 M (fun i => (hM i).1)).2.1.1 h1
  have : x ∈ (S.valuationRingPreimage : Set E) := h2
  rw [coe_Oc_eq_norm_ev_le_one_of_isStdRg hS] at this
  exact this.2

theorem _root_.Foliation.CodimOne.CurvesInputs.R_isHenselianLocalAt_Pw (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) : IsHenselianLocalAt (S.chartScaledHenselization c M) S.positiveValuationSet :=
  (hD5 c hc M hM).2.1.2.1

theorem _root_.Foliation.CodimOne.CurvesInputs.inv_mem_R_of_norm_ev_not_lt_one (hS : S.IsStandardRings) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) {x : E} (hx : x ∈ S.chartScaledHenselization c M)
    (h1 : ¬ ‖S.residueEval x‖ < 1) : x ≠ 0 ∧ x⁻¹ ∈ S.chartScaledHenselization c M := by
  obtain ⟨hH, hmax⟩ := CodimOne.CurvesInputs.R_isHenselianLocalAt_Pw hD5 hc hM
  have hu : IsUnit (⟨x, hx⟩ : S.chartScaledHenselization c M) := by
    by_contra hn
    have : (⟨x, hx⟩ : S.chartScaledHenselization c M) ∈ IsLocalRing.maximalIdeal (S.chartScaledHenselization c M) := hn
    exact h1 ((hmax _).1 this)
  obtain ⟨w, hw⟩ := hu
  have h2 : (((w : S.chartScaledHenselization c M) * ((w⁻¹ : (S.chartScaledHenselization c M)ˣ) : S.chartScaledHenselization c M) : S.chartScaledHenselization c M) : E) = 1 := by
    rw [w.mul_inv]; rfl
  rw [hw] at h2
  have hx' : x * (((w⁻¹ : (S.chartScaledHenselization c M)ˣ) : S.chartScaledHenselization c M) : E) = 1 := h2
  have hx0 : x ≠ 0 := by intro e; rw [e, zero_mul] at hx'; exact zero_ne_one hx'
  refine ⟨hx0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right hx']
  exact ((w⁻¹ : (S.chartScaledHenselization c M)ˣ) : S.chartScaledHenselization c M).2

theorem _root_.Foliation.CodimOne.CurvesInputs.Mv_mem_addSubgroup (G : AddSubgroup ℝ) {s0 M : ℝ} (hs0 : s0 ∈ G) (hM : M ∈ G) (i : Fin S.dim) :
    S.scaleExponent s0 M i ∈ G := by
  unfold scaleExponent
  split_ifs
  · rw [two_mul]; exact G.add_mem hM hM
  · rw [← nsmul_eq_mul]; exact G.add_mem hM (nsmul_mem hs0 _)

theorem _root_.Foliation.CodimOne.CurvesInputs.Mv_mem_divisibleValueGroup_and_chart_lattice {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
    (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT) :
    ∀ i, S.scaleExponent s0 M i ∈ divisibleValueGroup S.residueField ∧ S.scaleExponent s0 M i ∈ c.lattice := fun i =>
  ⟨CodimOne.CurvesInputs.Mv_mem_addSubgroup (divisibleValueGroup S.residueField).toAddSubgroup hCM.1 hCM.2.1 i,
    CodimOne.CurvesInputs.Mv_mem_addSubgroup c.lattice hMB.2.2.2.2.2.2.1.2.2.2.2.1 hMB.2.2.2.2.2.2.1.2.2.2.1 i⟩

section EpB
variable {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}

theorem _root_.Foliation.CodimOne.CurvesInputs.choices_C_mem_baseChartExponents : Ch.scaleConstant ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))

theorem _root_.Foliation.CodimOne.CurvesInputs.abs_mem_baseChartExponents : |s0| ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))))

theorem _root_.Foliation.CodimOne.CurvesInputs.bound_mem_baseChartExponents : M ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))))

theorem _root_.Foliation.CodimOne.CurvesInputs.Mv_sub_base_mem_baseChartExponents (i : Fin S.dim) : S.scaleExponent s0 M i - Ch.minScale ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem _root_.Foliation.CodimOne.CurvesInputs.bound_sub_margin_mem_baseChartExponents : M - S.dim * |s0| - Ch.scaleConstant - 1 ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inr (Or.inl rfl)

theorem _root_.Foliation.CodimOne.CurvesInputs.addValReal_ev_beta_sub_one_mem_baseChartExponents (j : Fin Ch.numIdealGenerators) (hj : S.residueEval (Ch.idealGenerators j) ≠ 0) :
    addValReal (S.residueEval (Ch.idealGenerators j)) - 1 ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))

theorem _root_.Foliation.CodimOne.CurvesInputs.abs_addValReal_x_div_mem_baseChartExponents (i : Fin S.frame.valueRank) : |addValReal (S.frame.valueCoord i)| / Ch.monomialValuationBound ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))

theorem _root_.Foliation.CodimOne.CurvesInputs.one_sub_sum_abs_addValReal_x_div_mem_baseChartExponents : 1 - ∑ i, |addValReal (S.frame.valueCoord i)| / Ch.monomialValuationBound ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

end EpB

theorem _root_.Foliation.CodimOne.CurvesInputs.choices_list_mem_R (hS : S.IsStandardRings) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (hL4 : ScaledHenselizationPassesDown S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ} (hCM : S.IsScaleChoice Ch Cq c s0 M γT)
    (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT) {h : E} (hh : h ∈ Ch.requiredList) : h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
  have hc : c.IsTowerChart := hMB.1
  have hBq : IsHenselianNormalSubring S (c.stageRing S.extendedTower.numBlocks) := CodimOne.CurvesInputs.chart_topRing_subset_normLeOneIn_isDominatedHenselianSubring_isIntegrallyClosed hS h7 c hc
  have h0 := hOK.requiredConstants_spec.2 h hh (c.stageRing S.extendedTower.numBlocks) hBq hMB.2.1
  have hle := hL4.2 Ch.minScale (S.scaleExponent s0 M) hOK.minScale_spec.1 (fun i => (CodimOne.CurvesInputs.Mv_mem_divisibleValueGroup_and_chart_lattice hCM hMB i).1) (c.stageRing S.extendedTower.numBlocks) hBq
    (fun i => CodimOne.CurvesInputs.chart_R_mono c (Nat.zero_le _) (hMB.2.2.2.2.2.2.2 _ (CodimOne.CurvesInputs.Mv_sub_base_mem_baseChartExponents i)))
  exact hle h0

theorem _root_.Foliation.CodimOne.CurvesInputs.A_le_R_Mv (hS : S.IsStandardRings) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (hL4 : ScaledHenselizationPassesDown S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ} (hCM : S.IsScaleChoice Ch Cq c s0 M γT)
    (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT) : S.affineRing ≤ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
  rw [← hOK.affineGenerators_spec.2]
  refine Algebra.adjoin_le ?_
  intro h hh
  exact CodimOne.CurvesInputs.choices_list_mem_R hS hOK hL4 h7 hCM hMB (Or.inl (Or.inl hh))

end

end Foliation.Curves.LocalToGlobal
