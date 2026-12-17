import Foliation.AllRanks.Local.TerminalCase.SimplicityAssembly
import Foliation.AllRanks.Local.TerminalCase.LinearCoeffUniqueness
import Foliation.AllRanks.Local.TerminalCase.ZBlockFormulaAndAdaptedDerivation
import Foliation.AllRanks.Local.TerminalCase.FrameExpansionOfDerivation
import Foliation.AllRanks.Local.TerminalCase.TerminalDerivationOnClosure

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open IsLocalRing Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GoodLocus Statement GradedData RuleLists Foliation.Statement TowerCharts
open Curves.Local.NormalModule

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

section Resid
variable {K : IntermediateField k Ω} {F : MonomialFrame K}
variable (hk1 : ∀ c ∈ residueCoordAlgClosure F, c ≠ 0 → ‖c‖ = 1)
variable (hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure F, ‖a - c‖ < 1)
include hk1 hk2

theorem residueInKappa_eq_of_norm_sub_lt_one {a b : Ω} (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ < 1) : residueInKappa F a = residueInKappa F b := by
  obtain ⟨hrb, hb'⟩ := residueInKappa_spec hk1 hk2 hb
  refine residueInKappa_eq_of_mem_of_close hk1 hrb ?_
  have e : a - residueInKappa F b = (a - b) + (b - residueInKappa F b) := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hab hb')

theorem residueInKappa_neg {a : Ω} (ha : ‖a‖ ≤ 1) : residueInKappa F (-a) = - residueInKappa F a := by
  obtain ⟨hra, ha'⟩ := residueInKappa_spec hk1 hk2 ha
  refine residueInKappa_eq_of_mem_of_close hk1 (neg_mem hra) ?_
  have e : -a - -residueInKappa F a = -(a - residueInKappa F a) := by ring
  rw [e, norm_neg]; exact ha'

theorem residueInKappa_sub {a b : Ω} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : residueInKappa F (a - b) = residueInKappa F a - residueInKappa F b := by
  have hb' : ‖-b‖ ≤ 1 := by rw [norm_neg]; exact hb
  rw [sub_eq_add_neg, residueInKappa_add hk1 hk2 ha hb', residueInKappa_neg hk1 hk2 hb, ← sub_eq_add_neg]

theorem residueInKappa_zero : residueInKappa F (0 : Ω) = 0 := residueInKappa_of_mem hk1 (zero_mem _)

end Resid

variable {S : StrictHenselianSetting k Ω E}

theorem residueInKappa_ev_row_coeff_unique (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) {y : E} {v w : ChartParamIndex S → E}
    (hv : ∀ q, v q ∈ S.chartScaledHenselization c M) (hw : ∀ q, w q ∈ S.chartScaledHenselization c M)
    (h1 : y - ∑ q, v q * chartParam S c M q ∈ S.maxIdealSqSet (S.chartScaledHenselization c M))
    (h2 : y - ∑ q, w q * chartParam S c M q ∈ S.maxIdealSqSet (S.chartScaledHenselization c M)) (q : ChartParamIndex S) :
    residueInKappa S.frame (S.residueEval (v q)) = residueInKappa S.frame (S.residueEval (w q)) := by
  classical
  have hk1 : ∀ c ∈ residueCoordAlgClosure S.frame, c ≠ 0 → ‖c‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hS.frame_standard.2
  have hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure S.frame, ‖a - c‖ < 1 := fun a ha =>
    exists_residueCoordAlgClosure_near hS.frame_standard.1.2.2 hS.frame_standard.2 ha
  obtain ⟨hreg, hspan, hcard⟩ := isRegularLocalRing_span_chartParam hS hP hc hM
  have hhens : IsHenselianLocalAt (S.chartScaledHenselization c M) S.positiveValuationSet := CodimOne.CurvesInputs.R_isHenselianLocalAt_Pw hP.b2D5 hc hM
  have hmax : ∀ a : S.chartScaledHenselization c M, a ∈ maximalIdeal (S.chartScaledHenselization c M) ↔ (a : E) ∈ S.positiveValuationSet := hhens.2
  have hOsh : ∀ y ∈ S.chartScaledHenselization c M, y ∈ S.strictHenselization := fun y hy => CodimOne.CurvesInputs.R_le_Osh hS hP.b2L2 hP.b2D5 hc hM hy
  have hnorm : ∀ y ∈ S.chartScaledHenselization c M, ‖S.residueEval y‖ ≤ 1 := fun y hy => CodimOne.CurvesInputs.norm_ev_le_one_of_mem_R hS hP.b2L2 hP.b2D5 hc hM hy
  have hmI : S.positiveValuationIdeal (S.chartScaledHenselization c M) = maximalIdeal (S.chartScaledHenselization c M) := by
    unfold positiveValuationIdeal
    have : {a : S.chartScaledHenselization c M | (a : E) ∈ S.positiveValuationSet} = (maximalIdeal (S.chartScaledHenselization c M) : Set (S.chartScaledHenselization c M)) := by
      ext a; exact (hmax a).symm
    rw [this, Ideal.span_eq]
  obtain ⟨a1, ha1, ha1m⟩ := h1
  obtain ⟨a2, ha2, ha2m⟩ := h2
  rw [hmI] at ha1m ha2m
  set prm : ChartParamIndex S → S.chartScaledHenselization c M := fun q => ⟨chartParam S c M q, chartParam_mem hS hP hc M q⟩ with hprm
  set r : ChartParamIndex S → S.chartScaledHenselization c M := fun q => ⟨v q - w q, sub_mem (hv q) (hw q)⟩ with hr
  have key : ∑ q, r q * prm q = a2 - a1 := by
    apply Subtype.ext
    push_cast [hr, hprm]
    rw [ha1, ha2]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hmem : ∑ q, r q * prm q ∈ maximalIdeal (S.chartScaledHenselization c M) ^ 2 := by
    rw [key]; exact Ideal.sub_mem _ ha2m ha1m
  have hq := coeff_mem_maximalIdeal_of_sum_mem_sq prm hspan hcard r hmem q
  rw [hmax] at hq
  have hq' : ‖S.residueEval (v q - w q)‖ < 1 := hq
  rw [ExpansionFormula.eval_sub hS (hOsh _ (hv q)) (hOsh _ (hw q))] at hq'
  exact residueInKappa_eq_of_norm_sub_lt_one hk1 hk2 (hnorm _ (hw q)) hq'

theorem exists_eq_add_of_mem_addSubmonoid_closure {ι : Type*} (g : ι → ℝ) {N : ℝ} (hN : N ∈ AddSubmonoid.closure (Set.range g)) :
    N ≠ 0 → ∃ i, ∃ N' ∈ AddSubmonoid.closure (Set.range g), N = g i + N' := by
  induction hN using AddSubmonoid.closure_induction with
  | mem x hx =>
    intro _
    obtain ⟨i, rfl⟩ := hx
    exact ⟨i, 0, zero_mem _, by ring⟩
  | zero => intro h; exact absurd rfl h
  | add x y hx hy ihx ihy =>
    intro h0
    by_cases hx0 : x = 0
    · subst hx0
      rw [zero_add] at h0 ⊢
      exact ihy h0
    · obtain ⟨i, x', hx', e⟩ := ihx hx0
      exact ⟨i, x' + y, add_mem hx' hy, by rw [e]; ring⟩

theorem exists_xpow_eq_xp_mul (hF : S.frame.IsMonomialFrame) (hmon : BaseMonomialMembership S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {N : ℝ}
    (hNG : N ∈ divisibleValueGroup S.residueField) (hN0 : N ≠ 0) (hNR : S.frame.valuePow N ∈ c.stageRing 0) :
    ∃ i, ∃ y ∈ c.stageRing 0, S.frame.valuePow N = c.monomial i * y := by
  have hcl : N ∈ AddSubmonoid.closure (Set.range c.toBaseChart.exponent) := (hmon c.toBaseChart hc.isBaseChart N hNG).1.1 hNR
  obtain ⟨i, N', hN', rfl⟩ := exists_eq_add_of_mem_addSubmonoid_closure _ hcl hN0
  refine ⟨i, S.frame.valuePow N', xpow_mem_baseRing_of_mem_exponent_closure hF c.toBaseChart hc.isBaseChart hN', ?_⟩
  rw [hF.valuePow_add _ (hc.isBaseChart.exponent_mem i) _ (nonneg_and_mem_divisibleValueGroup_of_mem_exponent_closure c.toBaseChart hc.isBaseChart hN').2]
  rfl

theorem chart_R_top_mem_Ka_norm_le_one (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {a : Ω}
    (ha : a ∈ c.stageRing S.extendedTower.numBlocks) : a ∈ algClosureInCompletion S.residueField ∧ ‖a‖ ≤ 1 := by
  have h := ((h7 S.extendedTower hS.extendedTower_spec.2.2.2.2.2.1 c hc).2 S.extendedTower.numBlocks le_rfl).1 ha
  have hLJ' : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2
  exact ⟨hLJ' ▸ h.1, h.2⟩

def InBoundaryIdeal (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (y : E) : Prop :=
  ∃ b : Fin S.frame.valueRank → E, (∀ i, b i ∈ S.chartScaledHenselization c M) ∧ y = ∑ i, b i * S.chartMonomialCoord c i

theorem inBoundaryIdeal_zero (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : InBoundaryIdeal S c M 0 :=
  ⟨fun _ => 0, fun _ => zero_mem _, by simp⟩

theorem inBoundaryIdeal_add {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ} {y z : E} (hy : InBoundaryIdeal S c M y) (hz : InBoundaryIdeal S c M z) :
    InBoundaryIdeal S c M (y + z) := by
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨b', hb', rfl⟩ := hz
  exact ⟨fun i => b i + b' i, fun i => add_mem (hb i) (hb' i), by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring⟩

theorem inBoundaryIdeal_mul {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ} {r y : E} (hr : r ∈ S.chartScaledHenselization c M) (hy : InBoundaryIdeal S c M y) :
    InBoundaryIdeal S c M (r * y) := by
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨fun i => r * b i, fun i => mul_mem hr (hb i), by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring⟩

theorem mem_R_of_inBoundaryIdeal (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} {y : E}
    (hy : InBoundaryIdeal S c M y) : y ∈ S.chartScaledHenselization c M := by
  obtain ⟨b, hb, rfl⟩ := hy
  exact Subalgebra.sum_mem _ fun i _ => mul_mem (hb i) (chartParam_mem hS hP hc M (.inl i))

theorem inBoundaryIdeal_up_xpow_mul (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (M : Fin S.dim → ℝ) {N : ℝ}
    (hNG : N ∈ divisibleValueGroup S.residueField) (hN0 : N ≠ 0) (hNR : S.frame.valuePow N ∈ c.stageRing 0) {y : Ω} (hy : y ∈ c.stageRing S.extendedTower.numBlocks) :
    InBoundaryIdeal S c M (S.residueEvalInv (S.frame.valuePow N * y)) := by
  classical
  have hF : S.frame.IsMonomialFrame := hS.frame_standard.2
  obtain ⟨i, y0, hy0, he⟩ := exists_xpow_eq_xp_mul hF hP.c1D5mon hc hNG hN0 hNR
  have hy0J : y0 ∈ c.stageRing S.extendedTower.numBlocks := TowerChart.R_monotone c (Nat.zero_le _) hy0
  have hyy : y0 * y ∈ c.stageRing S.extendedTower.numBlocks := mul_mem hy0J hy
  have hxK : c.monomial i ∈ algClosureInCompletion S.residueField := hF.valuePow_mem _ (hc.isBaseChart.exponent_mem i)
  rw [he, mul_assoc, up_mul_of_toIsStandardRings hS hP.b2L1 hxK (chart_R_top_mem_Ka_norm_le_one hS hP.c1L7 hc hyy).1]
  refine ⟨fun i' => if i' = i then S.residueEvalInv (y0 * y) else 0, fun i' => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact CodimOne.CurvesInputs.up_mem_R hP.b2L1 hS hP.c1L7 hc M hyy
    · exact zero_mem _
  · rw [Finset.sum_eq_single i]
    · dsimp only; rw [if_pos rfl, mul_comm]; rfl
    · intro i' _ hi'; dsimp only; rw [if_neg hi', zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem principalPart_omega_of_lt (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S) {Mv : Fin S.dim → ℝ}
    (hMG : ∀ i, Mv i ∈ divisibleValueGroup S.residueField) (X : Derivation k E E) (Bco : Fin S.dim → Fin S.dim → E) (L : Fin S.dim)
    (hL : (L : ℕ) < S.numRoots) :
    principalPart S X Bco Mv (S.scaledParam Mv L) = (S.residueEvalInv (Statement.derivParamLogResidue S X L) - S.residueEvalInv (Statement.monomialLogDerivative S X (Mv L))) * S.scaledParam Mv L := by
  have hd : ∀ i j, S.scaledParamDerivation Mv i (S.scaledParam Mv j) = if i = j then 1 else 0 := fun i j =>
    (ExpansionFormula.scaledParamDerivation_actsViaResidueEval_zero_and_apply_omega hS hL1 hDer hMG i).2 j
  change (derivationTauPart S X Mv + _ + _) (S.scaledParam Mv L) = _
  rw [Derivation.add_apply, Derivation.add_apply, derivationTauPart_omega hS hL1 hDer X hMG, zero_add,
    Curves.LocalToGlobal.derivation_finsetSum_apply, Curves.LocalToGlobal.derivation_finsetSum_apply]
  have e2 : ∀ l ∈ (Finset.univ : Finset (Fin S.dim)),
      (if S.numRoots ≤ (l : ℕ) then (S.liftedMonomial (-(Mv l)) * S.residueEvalInv (Statement.derivParamResidue S X l) +
          (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (Mv l' - Mv l) * Bco l l' * S.scaledParam Mv l' else 0) -
          S.residueEvalInv (Statement.monomialLogDerivative S X (Mv l)) * S.scaledParam Mv l) • S.scaledParamDerivation Mv l
        else (0 : Derivation k E E)) (S.scaledParam Mv L) = 0 := fun l _ => by
    split_ifs with hl
    · have hne : l ≠ L := fun h => by rw [h] at hl; omega
      rw [Derivation.smul_apply, hd, if_neg hne, smul_zero]
    · rfl
  rw [Finset.sum_eq_zero e2, add_zero, Finset.sum_eq_single L]
  · rw [if_pos hL, Derivation.smul_apply, hd, if_pos rfl, smul_eq_mul, mul_one]
  · intro l _ hlL
    split_ifs
    · rw [Derivation.smul_apply, hd, if_neg hlL, smul_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_univ L) h

end Foliation.AllRanks.Local.TerminalCase
