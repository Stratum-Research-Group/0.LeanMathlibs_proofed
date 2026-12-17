import Foliation.Curves.Local.Derivations.ExtendedPartialDerivDualBasis
import Foliation.Curves.Local.Derivations.ChartsOfSmallEta

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

lemma boundedDifferential_add (L : IntermediateField k Ω) (a b : Ω) : boundedDifferential L (a + b) = boundedDifferential L a + boundedDifferential L b := by
  ext θ; simp [boundedDifferential]

lemma nu_add_eq_of_lt [IsUltrametricDist Ω] {a b : Ω} (hab : addVal a < addVal b) : addVal (a + b) = addVal a := by
  refine le_antisymm ?_ (by simpa [min_eq_left hab.le] using min_le_nu_add' a b)
  by_contra H
  push Not at H
  have := min_le_nu_add' (a + b) (-b)
  rw [add_neg_cancel_right, nu_neg'] at this
  exact absurd this (not_le.mpr (lt_min H hab))

lemma le_coe_of_forall_pos_le_coe_add {a : EReal} {B : ℝ} (H : ∀ ε : ℝ, 0 < ε → a ≤ ((B : ℝ) : EReal) + (ε : EReal)) :
    a ≤ (B : EReal) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hr : 0 < r - B := by rw [EReal.coe_lt_coe_iff] at hr1; linarith
  have := H (r - B) hr
  rw [← EReal.coe_add, show B + (r - B) = r by ring] at this
  exact absurd (lt_of_lt_of_le hr2 this) (lt_irrefl _)

lemma br_le_differentialVal_boundedDifferential (hL15 : MaxThickTowerDerivationStructure K F) (L : IntermediateField k Ω) (x : Ω) :
    breadth L x ≤ differentialVal L (boundedDifferential L x) := by
  refine iSup_le fun a => (le_differentialVal_iff L _ _).mpr fun θ hθ => ?_
  have hb := bdd_of_maxThickTowerDerivationStructure hL15 (mem_boundedDerivations_of_boundedDerivationsKilling θ)
  have hθ0 := boundedDerivationsKilling_coe_ne_zero L hθ
  have hka : (θ : Derivation k Ω Ω) (a : Ω) = 0 := (Submodule.mem_inf.mp θ.2).2 a a.2
  have h1 := phi_add_nu_le (θ : Derivation k Ω Ω) (x - a)
  rw [map_sub, hka, sub_zero] at h1
  rw [← phi_coe_toReal hb hθ0, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _)), phi_coe_toReal hb hθ0, add_comm]
  exact h1

section
variable (h : IsStandardFramedSetup K F) (hL8 : ExistsChartWithRequirements K F) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F)
  (hL17 : ExistsMaxThickTower K F)
include h hL8 hL10 hL14 hL15 hL17

lemma differentialVal_boundedDifferential_le_br_of_mem_Ka (L : IntermediateField k Ω) (hM : IsThickTowerMember F L) (x : Ω) (hx : x ∈ algClosureInCompletion K)
    (hb : breadth L x ≠ ⊤) : differentialVal L (boundedDifferential L x) ≤ breadth L x := by
  classical
  have := h.1.2.1
  have hF := h.2
  obtain ⟨T, hTmax, j, hLj, hq, hy⟩ := hL17.2.1 L hM x hx hb
  subst hLj
  have hbot : breadth (T.stageField F j) x ≠ ⊥ :=
    ne_bot_of_le_ne_bot (nu_ne_bot' (x - 0)) (le_iSup (fun a : T.stageField F j => addVal (x - (a : Ω))) 0)
  rw [← EReal.coe_toReal hb hbot]
  refine le_coe_of_forall_pos_le_coe_add fun ε hε => ?_
  obtain ⟨c, hc, heta, -⟩ := existsChartSmallEtaWithRequirements K F h hL8 T hTmax.1 hTmax.2.1 ε hε
    (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅)
    (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ _ => by simp) (fun _ _ e he => by simp at he) (fun _ _ e he => by simp at he)
    (fun _ _ => by simp)
  have ht0 : 0 < T.blockLen j := by rw [hq]; exact one_pos
  let p : T.Index := ⟨j, ⟨0, ht0⟩⟩
  have hyp : T.elemAt p = x := hy _
  have hpj : j.val ≤ p.1.val := le_rfl
  have hbd := (iInf_nu_partialDeriv_le_differentialVal_le_add_eta h hL10 hL15 hL14 hTmax c hc j.val j.2.le (boundedDifferential (T.stageField F j) x)).2
  have hρ : c.radius p ∈ divisibleValueGroup K := (hc.isBlockData p.1 p.2).2.1

  have hval : boundedDifferential (T.stageField F j) x (extendedPartialDerivFamily h hL10 hL15 hTmax c hc j.val j.2.le ⟨p, hpj⟩) = F.valuePow (c.radius p) := by
    rw [boundedDifferential_apply_coe]
    show extendedPartialDeriv c p x = _
    have hkill := extendedPartialDeriv_apply_eq_zero_of_mem_towerField h hL10 hL15 hTmax c hc j.val j.2.le p hpj
    have ha : c.center p ∈ T.stageField F j := ((towerFieldsBasicFacts K F h).2.2.2.2 T hTmax.1 c hc p).1
    have hxp : F.valuePow (c.radius p) ∈ T.stageField F j := BlockTower.L_mono T F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF hρ)
    rw [← hyp, tower_eq_center_add_xpow_mul_normalizedCoord hF c hc p, map_add, Derivation.leibniz, hkill _ ha, hkill _ hxp,
      extendedPartialDeriv_apply_normalizedCoord h hL10 hL15 hTmax c hc p p, if_pos rfl, smul_eq_mul, smul_zero, mul_one, zero_add,
      add_zero]
  have h1 : (⨅ p', addVal (boundedDifferential (T.stageField F j) x (extendedPartialDerivFamily h hL10 hL15 hTmax c hc j.val j.2.le p'))) ≤
      ((c.radius p : ℝ) : EReal) := by
    refine (iInf_le _ ⟨p, hpj⟩).trans (le_of_eq ?_)
    rw [hval, nu_of_ne (hF.valuePow_ne_zero _ hρ), hF.addValReal_valuePow _ hρ]
  have h2 : ((c.radius p : ℝ) : EReal) ≤ breadth (T.stageField F j) x := by
    have := (radius_lt_nu_tower_sub_center c hc p).le.trans (nu_tower_sub_center_le_breadth c hc p)
    simpa [BlockTower.breadthAt, hyp] using this
  calc differentialVal (T.stageField F j) (boundedDifferential (T.stageField F j) x) ≤ ((c.radius p : ℝ) : EReal) + c.totalGap := hbd.trans (add_le_add h1 le_rfl)
    _ ≤ breadth (T.stageField F j) x + (ε : EReal) := add_le_add h2 heta.le
    _ = _ := by rw [EReal.coe_toReal hb hbot]

omit hL8 hL10 hL14 hL17 in
lemma formValuationOfDifferentialEqBreadth_of_differentialVal_boundedDifferential_le_br (hle : ∀ L : IntermediateField k Ω, IsThickTowerMember F L → ∀ x ∈ algClosureInCompletion K, breadth L x ≠ ⊤ →
    differentialVal L (boundedDifferential L x) ≤ breadth L x) : FormValuationOfDifferentialEqBreadth K F := by
  have := h.1.2.1
  intro L hM x
  refine le_antisymm ?_ (br_le_differentialVal_boundedDifferential hL15 L x)
  by_cases hb : breadth L x = ⊤
  · rw [hb]; exact le_top
  have hbot : breadth L x ≠ ⊥ :=
    ne_bot_of_le_ne_bot (nu_ne_bot' (x - 0)) (le_iSup (fun a : L => addVal (x - (a : Ω))) 0)
  set B := (breadth L x).toReal
  have hB : ((B : ℝ) : EReal) = breadth L x := EReal.coe_toReal hb hbot
  obtain ⟨x1, hx1, hd⟩ := h.1.2.2.dense_relAlgClosure.exists_dist_lt x (Real.exp_pos (-B))
  rw [dist_eq_norm, ← coe_lt_nu_iff'] at hd
  have hbr1 : breadth L x1 = breadth L x := by
    refine iSup_congr fun a => ?_
    have hle : addVal (x - (a : Ω)) ≤ ((B : ℝ) : EReal) :=
      hB ▸ le_iSup (fun a : L => addVal (x - (a : Ω))) a
    have : x1 - (a : Ω) = (x - a) + -(x - x1) := by ring
    rw [this, nu_add_eq_of_lt (by rw [nu_neg']; exact lt_of_le_of_lt hle hd)]
  have h1 : differentialVal L (boundedDifferential L x1) = breadth L x := by
    rw [← hbr1]
    exact le_antisymm (hle L hM x1 hx1 (hbr1 ▸ hb))
      (br_le_differentialVal_boundedDifferential hL15 L x1)
  have h2 : breadth L x < differentialVal L (boundedDifferential L (x - x1)) := by
    refine lt_of_lt_of_le ?_ (br_le_differentialVal_boundedDifferential hL15 L (x - x1))
    rw [← hB]
    have h0 : addVal (x - x1 - ((0 : L) : Ω)) ≤ breadth L (x - x1) :=
      le_iSup (fun a : L => addVal (x - x1 - (a : Ω))) 0
    rw [ZeroMemClass.coe_zero, sub_zero] at h0
    exact lt_of_lt_of_le hd h0
  have hsplit : boundedDifferential L x = boundedDifferential L x1 + boundedDifferential L (x - x1) := by rw [← boundedDifferential_add, add_sub_cancel]
  rw [hsplit, differentialVal_add_eq_of_lt L (h1 ▸ h2), h1]

end

variable (K F) in

theorem formValuationOfDifferentialEqBreadth (h : IsStandardFramedSetup K F) (hL8 : ExistsChartWithRequirements K F) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F)
    (hL15 : MaxThickTowerDerivationStructure K F) (hL17 : ExistsMaxThickTower K F) : FormValuationOfDifferentialEqBreadth K F :=
  formValuationOfDifferentialEqBreadth_of_differentialVal_boundedDifferential_le_br h hL15 fun L hM x hx hb => differentialVal_boundedDifferential_le_br_of_mem_Ka h hL8 hL10 hL14 hL15 hL17 L hM x hx hb

end Foliation.Curves.Local.Derivations
