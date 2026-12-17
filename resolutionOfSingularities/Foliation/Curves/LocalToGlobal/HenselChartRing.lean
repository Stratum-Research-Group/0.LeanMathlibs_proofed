import Foliation.Curves.LocalToGlobal.LiftAndMonomialAlgebra
import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem towerRing_le_succ (c : TowerChart S.frame S.extendedTower) (j : ℕ) : c.stageRing j ≤ c.stageRing (j + 1) := by
  intro x hx
  rw [TowerChart.stageRing]
  split_ifs
  · exact Local.Derivations.subset_henselizationIn' _ (Or.inl hx)
  · exact hx

theorem towerRing_mono (c : TowerChart S.frame S.extendedTower) {j j' : ℕ} (h : j ≤ j') : c.stageRing j ≤ c.stageRing j' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (towerRing_le_succ c _)

theorem towerRing_top_valuationSubring_henselian_normal (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) :
    (c.stageRing S.extendedTower.numBlocks : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) ∧ IsDominatedHenselianSubring (c.stageRing S.extendedTower.numBlocks) ∧ IsIntegrallyClosed (c.stageRing S.extendedTower.numBlocks) := by
  have ht := hS.extendedTower_spec
  obtain ⟨hsub, hH, -, -, -, -, hic, -⟩ := (h7 S.extendedTower ht.2.2.2.2.2.1 c hc).2 S.extendedTower.numBlocks le_rfl
  rw [ht.2.2.2.2.2.2] at hsub
  exact ⟨hsub, hH, hic⟩

theorem mem_Ka_of_mem_towerRing_top (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {a : Ω}
    (ha : a ∈ c.stageRing S.extendedTower.numBlocks) : a ∈ algClosureInCompletion S.residueField :=
  ((towerRing_top_valuationSubring_henselian_normal hS h7 c hc).1 ha).1

theorem up_mem_chartRing_of_mem_towerRing_top (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {a : Ω} (ha : a ∈ c.stageRing S.extendedTower.numBlocks) : S.residueEvalInv a ∈ S.chartRing c := by
  have := up_mem_liftFieldAlgClosure_and_ev_up h1 (mem_Ka_of_mem_towerRing_top hS h7 hc ha)
  exact ⟨this.1, by rw [this.2]; exact ha⟩

theorem chartRing_subset_henselRing (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : S.chartRing c ⊆ S.chartScaledHenselization c M :=
  fun _ h => generators_subset_henselizationIn _ _ _ (Or.inl h)

theorem omega_mem_henselRing (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (i : Fin S.dim) : S.scaledParam M i ∈ S.chartScaledHenselization c M :=
  generators_subset_henselizationIn _ _ _ (Or.inr ⟨i, rfl⟩)

theorem up_mem_henselRing (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) {a : Ω} (ha : a ∈ c.stageRing S.extendedTower.numBlocks) : S.residueEvalInv a ∈ S.chartScaledHenselization c M :=
  chartRing_subset_henselRing c M (up_mem_chartRing_of_mem_towerRing_top h1 hS h7 hc ha)

theorem x_mem_henselRing_of_xpow_mem (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) {a : ℝ} (ha : S.frame.valuePow a ∈ c.stageRing 0) : S.liftedMonomial a ∈ S.chartScaledHenselization c M :=
  up_mem_henselRing h1 hS h7 hc M (towerRing_mono c (Nat.zero_le _) ha)

theorem chartMonomialCoord_mem_henselRing (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) (i : Fin S.frame.valueRank) : S.chartMonomialCoord c i ∈ S.chartScaledHenselization c M := by
  refine x_mem_henselRing_of_xpow_mem h1 hS h7 hc M ?_
  show c.toBaseChart.monomial i ∈ c.toBaseChart.baseRing
  exact Local.Derivations.subset_henselizationIn' _ (Or.inr ⟨i, rfl⟩)

theorem towerCoord_mem_towerRing_top (c : TowerChart S.frame S.extendedTower) (p : S.extendedTower.Index) : c.normalizedCoord p ∈ c.stageRing S.extendedTower.numBlocks := by
  have h : c.normalizedCoord p ∈ c.stageRing (p.1.val + 1) := by
    rw [TowerChart.stageRing, dif_pos p.1.2]
    exact Local.Derivations.subset_henselizationIn' _ (Or.inr ⟨p.2, rfl⟩)
  exact towerRing_mono c p.1.2 h

theorem henselRing_le_Osh (hS : S.IsStandard) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) : S.chartScaledHenselization c M ≤ S.strictHenselization := by
  intro x hx
  have h1 : x ∈ S.valuationRingScaledHenselization M := (hD5 c hc M hM).1 hx
  have h2 : x ∈ S.valuationRingPreimage := (hL2.2.2.2.2.2.2 M (fun i => (hM i).1)).2.1.1 h1
  have : x ∈ (S.valuationRingPreimage : Set E) := h2
  rw [coe_Oc_eq_setOf hS] at this
  exact this.1

theorem norm_ev_le_one_of_mem_henselRing (hS : S.IsStandard) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) {x : E} (hx : x ∈ S.chartScaledHenselization c M) :
    ‖S.residueEval x‖ ≤ 1 := by
  have h1 : x ∈ S.valuationRingScaledHenselization M := (hD5 c hc M hM).1 hx
  have h2 : x ∈ S.valuationRingPreimage := (hL2.2.2.2.2.2.2 M (fun i => (hM i).1)).2.1.1 h1
  have : x ∈ (S.valuationRingPreimage : Set E) := h2
  rw [coe_Oc_eq_setOf hS] at this
  exact this.2

theorem henselRing_isHenselianLocalAt (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) : IsHenselianLocalAt (S.chartScaledHenselization c M) S.positiveValuationSet :=
  (hD5 c hc M hM).2.1.2.1

theorem inverse_mem_henselRing_of_norm_ev_eq_one (hS : S.IsStandard) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) {x : E} (hx : x ∈ S.chartScaledHenselization c M)
    (h1 : ¬ ‖S.residueEval x‖ < 1) : x ≠ 0 ∧ x⁻¹ ∈ S.chartScaledHenselization c M := by
  obtain ⟨hH, hmax⟩ := henselRing_isHenselianLocalAt hD5 hc hM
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

theorem mv_mem_addSubgroup (G : AddSubgroup ℝ) {s0 M : ℝ} (hs0 : s0 ∈ G) (hM : M ∈ G) (i : Fin S.dim) :
    S.scaleExponent s0 M i ∈ G := by
  unfold scaleExponent
  split_ifs
  · rw [two_mul]; exact G.add_mem hM hM
  · rw [← nsmul_eq_mul]; exact G.add_mem hM (nsmul_mem hs0 _)

theorem mv_mem_divisibleValueGroup_and_Lat {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
    (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT) :
    ∀ i, S.scaleExponent s0 M i ∈ divisibleValueGroup S.residueField ∧ S.scaleExponent s0 M i ∈ c.lattice := fun i =>
  ⟨mv_mem_addSubgroup (divisibleValueGroup S.residueField).toAddSubgroup hCM.1 hCM.2.1 i,
    mv_mem_addSubgroup c.lattice hMB.2.2.2.2.2.2.1.2.2.2.2.1 hMB.2.2.2.2.2.2.1.2.2.2.1 i⟩

section EpB
variable {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}

theorem choiceConstant_mem_baseChartExponents : Ch.scaleConstant ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))

theorem abs_shift_mem_baseChartExponents : |s0| ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))))

theorem exponentBound_mem_baseChartExponents : M ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))))

theorem mv_sub_baseExponent_mem_baseChartExponents (i : Fin S.dim) : S.scaleExponent s0 M i - Ch.minScale ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem exponentBound_sub_mem_baseChartExponents : M - S.dim * |s0| - Ch.scaleConstant - 1 ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inr (Or.inl rfl)

theorem valuation_idealGen_sub_one_mem_baseChartExponents (j : Fin Ch.numIdealGenerators) (hj : S.residueEval (Ch.idealGenerators j) ≠ 0) :
    addValReal (S.residueEval (Ch.idealGenerators j)) - 1 ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))

theorem abs_valuation_frameCoord_div_mem_baseChartExponents (i : Fin S.frame.valueRank) : |addValReal (S.frame.valueCoord i)| / Ch.monomialValuationBound ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))

theorem one_sub_sum_abs_valuation_div_mem_baseChartExponents : 1 - ∑ i, |addValReal (S.frame.valueCoord i)| / Ch.monomialValuationBound ∈ S.baseChartExponents Ch Cq c s0 M γT := by
  unfold baseChartExponents
  exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

end EpB

theorem listed_mem_henselRing (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (hL4 : ScaledHenselizationPassesDown S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ} (hCM : S.IsScaleChoice Ch Cq c s0 M γT)
    (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT) {h : E} (hh : h ∈ Ch.requiredList) : h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
  have hc : c.IsTowerChart := hMB.1
  have hBq : IsHenselianNormalSubring S (c.stageRing S.extendedTower.numBlocks) := towerRing_top_valuationSubring_henselian_normal hS h7 c hc
  have h0 := hOK.requiredConstants_spec.2 h hh (c.stageRing S.extendedTower.numBlocks) hBq hMB.2.1
  have hle := hL4.2 Ch.minScale (S.scaleExponent s0 M) hOK.minScale_spec.1 (fun i => (mv_mem_divisibleValueGroup_and_Lat hCM hMB i).1) (c.stageRing S.extendedTower.numBlocks) hBq
    (fun i => towerRing_mono c (Nat.zero_le _) (hMB.2.2.2.2.2.2.2 _ (mv_sub_baseExponent_mem_baseChartExponents i)))
  exact hle h0

theorem chartAlgebra_le_henselRing (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (hL4 : ScaledHenselizationPassesDown S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ} (hCM : S.IsScaleChoice Ch Cq c s0 M γT)
    (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT) : S.affineRing ≤ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
  rw [← hOK.affineGenerators_spec.2]
  refine Algebra.adjoin_le ?_
  intro h hh
  exact listed_mem_henselRing hS hOK hL4 h7 hCM hMB (Or.inl (Or.inl hh))

end

end Foliation.Curves.LocalToGlobal
