import Foliation.Curves.Local.Derivations.FormValuationDifferential
import Foliation.Curves.Local.Derivations.FormRestrictionSurjective

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

lemma coe_le_of_forall_pos_coe_sub_le {V : ℝ} {s : EReal}
    (H : ∀ ε : ℝ, 0 < ε → (((V - ε : ℝ)) : EReal) ≤ s) : ((V : ℝ) : EReal) ≤ s := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hr : 0 < V - r := by rw [EReal.coe_lt_coe_iff] at hr2; linarith
  have := H (V - r) hr
  rw [show V - (V - r) = r by ring] at this
  exact absurd (lt_of_le_of_lt this hr1) (lt_irrefl _)

section
variable (h : IsStandardFramedSetup K F) (hL8 : ExistsChartWithRequirements K F) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F)
include h hL8 hL10 hL14 hL15

omit hL8 hL14 in
lemma extendedPartialDerivBasis_coord {T : BlockTower Ω} (hT : T.IsMaximalThick F) (c : TowerChart F T) (hc : c.IsTowerChart) (j : ℕ)
    (hj : j ≤ T.numBlocks) (p q : {p : T.Index // j ≤ p.1.val}) :
    (extendedPartialDerivBasis h hL10 hL15 hT c hc j hj).coord q (extendedPartialDerivFamily h hL10 hL15 hT c hc j hj p) =
      if p = q then 1 else 0 := by
  classical
  rw [← extendedPartialDerivBasis_apply h hL10 hL15 hT c hc j hj p, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

lemma differentialVal_le_iSup_differentialVal_dualMap_eq {T : BlockTower Ω} (hT : T.IsMaximalThick F) (i i' : ℕ) (hii : i ≤ i') (hi' : i' ≤ T.numBlocks)
    (hle : boundedDerivationsKilling (T.stageField F i') ≤ boundedDerivationsKilling (T.stageField F i)) (ω' : BoundedDifferentials (T.stageField F i')) :
    differentialVal (T.stageField F i') ω' ≤
                   ⨆ (ω : BoundedDifferentials (T.stageField F i)) (_ : (Submodule.inclusion hle).dualMap ω = ω'), differentialVal (T.stageField F i) ω := by
  classical
  have := h.1.2.1
  have hi : i ≤ T.numBlocks := hii.trans hi'
  by_cases hω0 : ω' = 0
  · subst hω0
    refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (0 : BoundedDifferentials (T.stageField F i)) (map_zero _) le_rfl)
    rw [differentialVal_zero, differentialVal_zero]
  have hM' : IsThickTowerMember F (T.stageField F i') := ⟨T, hT.1, hT.2.1, i', hi', rfl⟩
  rw [← differentialVal_coe_toReal h hL15 hM' hω0]
  refine coe_le_of_forall_pos_coe_sub_le fun ε hε => ?_
  obtain ⟨c, hc, heta, -⟩ := existsChartSmallEtaWithRequirements K F h hL8 T hT.1 hT.2.1 ε hε
    (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅)
    (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ _ => by simp) (fun _ _ e he => by simp at he) (fun _ _ e he => by simp at he)
    (fun _ _ => by simp)
  let up : {p : T.Index // i' ≤ p.1.val} → {p : T.Index // i ≤ p.1.val} := fun q => ⟨q.1, hii.trans q.2⟩
  have up_inj : ∀ q q', up q = up q' ↔ q = q' := fun q q' =>
    ⟨fun e => Subtype.ext (by simpa [up] using congrArg Subtype.val e), fun e => by rw [e]⟩
  let ωR : BoundedDifferentials (T.stageField F i) :=
    ∑ q, ω' (extendedPartialDerivFamily h hL10 hL15 hT c hc i' hi' q) • (extendedPartialDerivBasis h hL10 hL15 hT c hc i hi).coord (up q)
  have hincl : ∀ q, Submodule.inclusion hle (extendedPartialDerivFamily h hL10 hL15 hT c hc i' hi' q) =
      extendedPartialDerivFamily h hL10 hL15 hT c hc i hi (up q) := fun q => Subtype.ext rfl

  have hlift : (Submodule.inclusion hle).dualMap ωR = ω' := by
    refine (extendedPartialDerivBasis h hL10 hL15 hT c hc i' hi').ext fun q => ?_
    rw [extendedPartialDerivBasis_apply, LinearMap.dualMap_apply, hincl]
    simp only [ωR, LinearMap.sum_apply, LinearMap.smul_apply, extendedPartialDerivBasis_coord, up_inj,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  set X := ⨅ q, addVal (ω' (extendedPartialDerivFamily h hL10 hL15 hT c hc i' hi' q))

  have hXR : X ≤ differentialVal (T.stageField F i) ωR := by
    refine le_trans ?_ (iInf_nu_partialDeriv_le_differentialVal_le_add_eta h hL10 hL15 hL14 hT c hc i hi ωR).1
    refine le_iInf fun p => ?_
    simp only [ωR, LinearMap.sum_apply, LinearMap.smul_apply, extendedPartialDerivBasis_coord, smul_eq_mul]
    refine le_nu_finset_sum _ _ _ fun q _ => ?_
    split_ifs with hpq
    · rw [mul_one]; exact iInf_le _ q
    · rw [mul_zero, nu_zero']; exact le_top

  have hup := (iInf_nu_partialDeriv_le_differentialVal_le_add_eta h hL10 hL15 hL14 hT c hc i' hi' ω').2
  rw [← differentialVal_coe_toReal h hL15 hM' hω0] at hup
  have hVX : (((differentialVal (T.stageField F i') ω').toReal - ε : ℝ) : EReal) ≤ X := by
    by_contra hX
    push Not at hX
    have h1 : X + (ε : EReal) < (((differentialVal (T.stageField F i') ω').toReal : ℝ) : EReal) := by
      have := EReal.add_lt_add_right_coe hX ε
      rwa [← EReal.coe_add, sub_add_cancel] at this
    exact absurd (hup.trans (add_le_add le_rfl heta.le)) (not_le.mpr h1)
  exact hVX.trans (hXR.trans (le_iSup₂_of_le ωR hlift le_rfl))

end

variable (K F) in

theorem formRestrictionSurjectiveKernelValuation (h : IsStandardFramedSetup K F) (hL8 : ExistsChartWithRequirements K F) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F)
    (hL15 : MaxThickTowerDerivationStructure K F) (hL17 : ExistsMaxThickTower K F) : FormRestrictionSurjectiveKernelValuation K F := by
  intro T hT hTh j j' hjj hj'
  obtain ⟨hle, hs, hk⟩ := dualMap_inclusion_boundedDerivationsKilling_surjective_ker_eq_span_boundedDifferential hL15 T hT hTh j j' hjj hj'
  refine ⟨hle, hs, hk, fun ω' => le_antisymm ?_ (iSup₂_le fun ω hω => hω ▸ differentialVal_le_differentialVal_dualMap_inclusion hle ω)⟩
  obtain ⟨T', hT', i, hi, i', hi', hii, e1, e2⟩ := hL17.2.2 T hT hTh j j' hjj hj'
  have key : ∀ (L L' : IntermediateField k Ω) (hle' : boundedDerivationsKilling L' ≤ boundedDerivationsKilling L), L = T'.stageField F i →
      L' = T'.stageField F i' → ∀ ω'' : BoundedDifferentials L', differentialVal L' ω'' ≤
        ⨆ (ω : BoundedDifferentials L) (_ : (Submodule.inclusion hle').dualMap ω = ω''), differentialVal L ω := by
    intro L L' hle' hL hL'
    subst hL hL'
    exact differentialVal_le_iSup_differentialVal_dualMap_eq h hL8 hL10 hL14 hL15 hT' i i' hii hi' hle'
  exact key _ _ hle e1.symm e2.symm ω'

end Foliation.Curves.Local.Derivations
