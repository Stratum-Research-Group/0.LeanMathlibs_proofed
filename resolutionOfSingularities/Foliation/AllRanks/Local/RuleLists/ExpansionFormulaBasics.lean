import Foliation.AllRanks.Local.RuleLists.GradedTowerCharts
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.Curves.LocalToGlobal.NormalizedDerivationFormula

universe u

namespace Foliation.AllRanks.Local.RuleLists.ExpansionFormula

open Curves.LocalToGlobal Curves.Local.Derivations Curves.Local.BoundedCase CoordinateDerivation Foliation.Statement
open StrictHenselianSetting
open ChartDerivationExponent

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

section Ev
variable (hS : S.IsStandardRings)
include hS

theorem isMonomialFrame_frame : S.frame.IsMonomialFrame := hS.frame_standard.2

theorem isTower_extendedTower : S.extendedTower.IsBlockTower S.frame := hS.extendedTower_spec.2.2.2.2.2.1

theorem topField_eq_algebraicClosure : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2

theorem towerElement_mem_algebraicClosure (p : S.extendedTower.Index) : S.extendedTower.elemAt p ∈ algClosureInCompletion S.residueField := by
  rw [← topField_eq_algebraicClosure hS]
  exact L_le_L_top S.extendedTower S.frame (p.1.val + 1) (S.extendedTower.y_mem_L_succ S.frame p.1 p.2)

theorem residueCoord_mem_algebraicClosure (p : S.CoordIndex) : S.residueCoord p ∈ algClosureInCompletion S.residueField := by
  rcases p with i | j | p
  · exact le_relAlgClosure _ ((isMonomialFrame_frame hS).valueCoord_mem i)
  · exact le_relAlgClosure _ ((isMonomialFrame_frame hS).residueCoord_mem j)
  · exact towerElement_mem_algebraicClosure hS p

theorem isDualCoordinateDerivation_coordDerivation (p : S.CoordIndex) : IsDualCoordinateDerivation S.frame S.extendedTower (S.coordDerivation p) := by
  have hcase : S.IsCoordDerivation p (S.coordDerivation p) ∨ S.coordDerivation p = 0 := by
    unfold coordDerivation
    split_ifs with h
    · exact Or.inl h.choose_spec
    · exact Or.inr rfl
  rcases hcase with hI | h0
  · have key : ∀ p' : S.CoordIndex, derivationToFun (S.coordDerivation p) (S.residueCoord p') =
        if p = p' then (if p.isLeft then S.residueCoord p else 1) else 0 := by
      intro p'
      rw [derivationToFun_eq_apply _ (residueCoord_mem_algebraicClosure hS p'), hI p' ⟨_, residueCoord_mem_algebraicClosure hS p'⟩ rfl]
    refine ⟨fun i => ?_, fun j => ?_, fun q => ?_⟩
    · have := key (.inl i)
      simp only [residueCoord] at this
      by_cases h : p = .inl i
      · subst h; exact ⟨1, by rw [this]; simp⟩
      · exact ⟨0, by rw [this, if_neg h]; simp⟩
    · have := key (.inr (.inl j))
      simp only [residueCoord] at this
      by_cases h : p = .inr (.inl j)
      · subst h; right; rw [this]; simp
      · left; rw [this, if_neg h]
    · have := key (.inr (.inr q))
      simp only [residueCoord] at this
      by_cases h : p = .inr (.inr q)
      · subst h; right; rw [this]; simp
      · left; rw [this, if_neg h]
  · rw [h0]
    exact ⟨fun i => ⟨0, by rw [ChartDerivationExponent.derivationToFun_zero_derivation]; simp⟩, fun j => Or.inl (ChartDerivationExponent.derivationToFun_zero_derivation _),
      fun q => Or.inl (ChartDerivationExponent.derivationToFun_zero_derivation _)⟩

theorem eval_zero : S.residueEval 0 = 0 := by simpa using hS.residueEval_algebraMap 0

theorem eval_one : S.residueEval 1 = 1 := by simpa using hS.residueEval_algebraMap 1

theorem eval_sub {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) : S.residueEval (a - b) = S.residueEval a - S.residueEval b := by
  have h := hS.residueEval_add (a - b) (S.strictHenselization.sub_mem ha hb) b hb
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.strictHenselization) :
    S.residueEval (∑ i ∈ s, f i) = ∑ i ∈ s, S.residueEval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_zero hS]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hS.residueEval_add _ (hf i (Finset.mem_insert_self _ _)) _
        (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem O_le_Osharp : S.localRing ≤ S.kummerNormalization := by
  intro h hh
  have hK : h ∈ S.functionField := by
    have : h ∈ (S.localRing : Set E) := hh
    rw [hS.localRing_eq] at this
    obtain ⟨a, b, -, rfl⟩ := this
    exact S.functionField.div_mem (hS.affineRing_le a.2) (hS.affineRing_le b.2)
  have : h ∈ (S.kummerNormalization : Set E) := by
    rw [hS.kummerNormalization_eq]
    refine ⟨?_, isIntegral_algebraMap (R := S.localRing) (x := (⟨h, hh⟩ : S.localRing))⟩
    exact (IntermediateField.adjoin S.functionField _).algebraMap_mem ⟨h, hK⟩
  exact this

theorem O_le_Osh : S.localRing ≤ S.strictHenselization := (O_le_Osharp hS).trans hS.kummerNormalization_le

theorem residueCoordLift_and_inv_mem_O (p : S.CoordIndex) : S.residueCoordLift p ∈ S.localRing ∧ (S.residueCoordLift p)⁻¹ ∈ S.localRing := by
  obtain ⟨a, b, ha, hb, he⟩ := hS.residueCoordLift_fraction p
  have hO : ∀ z : E, (∃ a b : S.affineRing, b ∉ S.centrePrime ∧ z = (a : E) / (b : E)) → z ∈ S.localRing := by
    intro z hz
    have : z ∈ (S.localRing : Set E) := by rw [hS.localRing_eq]; exact hz
    exact this
  refine ⟨hO _ ⟨a, b, hb, he⟩, hO _ ⟨b, a, ha, ?_⟩⟩
  rw [he, inv_div]

theorem eval_residueCoordLift (p : S.CoordIndex) : S.residueEval (S.residueCoordLift p) = S.residueCoord p := by
  rw [hS.residueEval_eq_residueMap _ (residueCoordLift_and_inv_mem_O hS p).1, hS.residueMap_residueCoordLift]

theorem residueCoordLift_ne_zero (p : S.CoordIndex) (hp : S.residueCoord p ≠ 0) : S.residueCoordLift p ≠ 0 := by
  intro h0
  apply hp
  rw [← eval_residueCoordLift hS p, h0, eval_zero hS]

theorem derivCoordCoeff_mem_Osharp {X : Derivation k E E} (hX : GradedData.IsLogDerivation S X) (p : S.CoordIndex) : Statement.derivCoordCoeff S X p ∈ S.kummerNormalization := by
  have hB := O_le_Osharp hS (residueCoordLift_and_inv_mem_O hS p).1
  rcases p with i | j | q
  · show X (S.monomialCoordLift i) / S.monomialCoordLift i ∈ S.kummerNormalization
    rw [div_eq_mul_inv]
    exact S.kummerNormalization.mul_mem (hX.1 _ hB) (O_le_Osharp hS (residueCoordLift_and_inv_mem_O hS (.inl i)).2)
  · exact hX.1 _ hB
  · exact hX.1 _ hB

theorem eval_mem_algebraicClosure {h : E} (hh : h ∈ S.strictHenselization) : S.residueEval h ∈ algClosureInCompletion S.residueField := hS.residueEval_mem h hh

theorem one_mem_liftFieldAlgClosure : (1 : E) ∈ S.liftFieldAlgClosure := ⟨S.strictHenselization.one_mem, isAlgebraic_one⟩

end Ev

section Up
variable (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S)
include hS hL1

theorem eval_injOn_liftFieldAlgClosure : ∀ a ∈ S.liftFieldAlgClosure, ∀ b ∈ S.liftFieldAlgClosure, S.residueEval a = S.residueEval b → a = b := hL1.2.2.2.2.1

theorem exists_intermediateField_eq_liftFieldAlgClosure : ∃ L : IntermediateField k E, (L : Set E) = S.liftFieldAlgClosure := hL1.2.2.2.1

theorem lift_mem_liftFieldAlgClosure_and_eval_lift {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a := by
  obtain ⟨h, hh, he⟩ := hL1.2.2.2.2.2.1 a ha
  exact residueEvalInv_spec ⟨h, hh, he⟩

theorem lift_eval {b : E} (hb : b ∈ S.liftFieldAlgClosure) : S.residueEvalInv (S.residueEval b) = b := residueEvalInv_residueEval (eval_injOn_liftFieldAlgClosure hS hL1) hb

theorem mul_mem_liftFieldAlgClosure {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a * b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_eq_liftFieldAlgClosure hS hL1
  rw [← hL] at ha hb ⊢; exact L.mul_mem ha hb

theorem add_mem_liftFieldAlgClosure {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a + b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_eq_liftFieldAlgClosure hS hL1
  rw [← hL] at ha hb ⊢; exact L.add_mem ha hb

theorem inv_mem_liftFieldAlgClosure {a : E} (ha : a ∈ S.liftFieldAlgClosure) : a⁻¹ ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_eq_liftFieldAlgClosure hS hL1
  rw [← hL] at ha ⊢; exact L.inv_mem ha

theorem algebraMap_mem_liftFieldAlgClosure (c : k) : algebraMap k E c ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_eq_liftFieldAlgClosure hS hL1
  rw [← hL]; exact L.algebraMap_mem c

theorem eval_mem_algebraicClosure_of_mem_liftFieldAlgClosure {a : E} (ha : a ∈ S.liftFieldAlgClosure) : S.residueEval a ∈ algClosureInCompletion S.residueField := hS.residueEval_mem a ha.1

theorem lift_mul {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a * b) = S.residueEvalInv a * S.residueEvalInv b := by
  obtain ⟨h1, h2⟩ := lift_mem_liftFieldAlgClosure_and_eval_lift hS hL1 ha
  obtain ⟨h3, h4⟩ := lift_mem_liftFieldAlgClosure_and_eval_lift hS hL1 hb
  obtain ⟨h5, h6⟩ := lift_mem_liftFieldAlgClosure_and_eval_lift hS hL1 ((algClosureInCompletion S.residueField).mul_mem ha hb)
  refine eval_injOn_liftFieldAlgClosure hS hL1 _ h5 _ (mul_mem_liftFieldAlgClosure hS hL1 h1 h3) ?_
  rw [h6, hS.residueEval_mul _ h1.1 _ h3.1, h2, h4]

theorem lift_add {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a + b) = S.residueEvalInv a + S.residueEvalInv b := by
  obtain ⟨h1, h2⟩ := lift_mem_liftFieldAlgClosure_and_eval_lift hS hL1 ha
  obtain ⟨h3, h4⟩ := lift_mem_liftFieldAlgClosure_and_eval_lift hS hL1 hb
  obtain ⟨h5, h6⟩ := lift_mem_liftFieldAlgClosure_and_eval_lift hS hL1 ((algClosureInCompletion S.residueField).add_mem ha hb)
  refine eval_injOn_liftFieldAlgClosure hS hL1 _ h5 _ (add_mem_liftFieldAlgClosure hS hL1 h1 h3) ?_
  rw [h6, hS.residueEval_add _ h1.1 _ h3.1, h2, h4]

theorem lift_algebraMap (c : k) : S.residueEvalInv (algebraMap k Ω c) = algebraMap k E c := by
  have := lift_eval hS hL1 (algebraMap_mem_liftFieldAlgClosure hS hL1 c)
  rwa [hS.residueEval_algebraMap] at this

theorem lift_ratCast (q : ℚ) : S.residueEvalInv (q : Ω) = (q : E) := by
  have := lift_algebraMap hS hL1 (q : k)
  rwa [map_ratCast, map_ratCast] at this

theorem lift_zero : S.residueEvalInv (0 : Ω) = 0 := by
  have := lift_algebraMap hS hL1 0; rwa [map_zero, map_zero] at this

theorem lift_one : S.residueEvalInv (1 : Ω) = 1 := by
  have := lift_algebraMap hS hL1 1; rwa [map_one, map_one] at this

theorem lift_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (∑ i ∈ s, f i) = ∑ i ∈ s, S.residueEvalInv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lift_zero hS hL1]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      lift_add hS hL1 (hf i (Finset.mem_insert_self _ _)) (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem lift_sub {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a - b) = S.residueEvalInv a - S.residueEvalInv b := by
  have := lift_add hS hL1 ((algClosureInCompletion S.residueField).sub_mem ha hb) hb
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem lift_inv {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a⁻¹ = (S.residueEvalInv a)⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero, lift_zero hS hL1, inv_zero]
  · have e := lift_mul hS hL1 ha ((algClosureInCompletion S.residueField).inv_mem ha)
    rw [mul_inv_cancel₀ h0, lift_one hS hL1] at e
    exact eq_inv_of_mul_eq_one_right e.symm

theorem lift_ne_zero {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (h0 : a ≠ 0) : S.residueEvalInv a ≠ 0 := by
  intro e
  have := (lift_mem_liftFieldAlgClosure_and_eval_lift hS hL1 ha).2
  rw [e, eval_zero hS] at this
  exact h0 this.symm

theorem xpow_mem_liftFieldAlgClosure_and_eval_xpow {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial γ ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.liftedMonomial γ) = S.frame.valuePow γ :=
  lift_mem_liftFieldAlgClosure_and_eval_lift hS hL1 ((isMonomialFrame_frame hS).valuePow_mem _ hγ)

theorem xpow_add {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (γ + δ) = S.liftedMonomial γ * S.liftedMonomial δ := by
  unfold liftedMonomial
  rw [(isMonomialFrame_frame hS).valuePow_add γ hγ δ hδ, lift_mul hS hL1 ((isMonomialFrame_frame hS).valuePow_mem _ hγ) ((isMonomialFrame_frame hS).valuePow_mem _ hδ)]

theorem xpow_zero : S.liftedMonomial 0 = 1 := by
  unfold liftedMonomial
  rw [Curves.Local.Derivations.xpow_zero (isMonomialFrame_frame hS)]
  have := lift_eval hS hL1 (one_mem_liftFieldAlgClosure hS); rwa [eval_one hS] at this

theorem xpow_ne_zero {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial γ ≠ 0 := by
  intro h0
  have := (xpow_mem_liftFieldAlgClosure_and_eval_xpow hS hL1 hγ).2
  rw [h0, eval_zero hS] at this
  exact (isMonomialFrame_frame hS).valuePow_ne_zero _ hγ this.symm

theorem xpow_neg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (-γ) = (S.liftedMonomial γ)⁻¹ := by
  have h := xpow_add hS hL1 hγ (neg_mem hγ)
  rw [add_neg_cancel, xpow_zero hS hL1] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem xpow_sub {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (γ - δ) = S.liftedMonomial γ / S.liftedMonomial δ := by
  rw [sub_eq_add_neg, xpow_add hS hL1 hγ (neg_mem hδ), xpow_neg hS hL1 hδ, div_eq_mul_inv]

theorem lift_mem_chartRing {c : TowerChart S.frame S.extendedTower} (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) {a : Ω} (ha : a ∈ c.stageRing S.extendedTower.numBlocks) :
    S.residueEvalInv a ∈ S.chartRing c := by
  have hK : a ∈ algClosureInCompletion S.residueField := by
    have := ((h7 S.extendedTower (isTower_extendedTower hS) c hc).2 S.extendedTower.numBlocks le_rfl).1 ha
    rw [← topField_eq_algebraicClosure hS]; exact this.1
  obtain ⟨h1, h2⟩ := lift_mem_liftFieldAlgClosure_and_eval_lift hS hL1 hK
  exact ⟨h1, by rw [h2]; exact ha⟩

end Up

section Der
variable (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S)
include hS hL1 hDer

theorem coordDerivationScaled_actsViaResidueEval_and_apply_omega {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p : S.CoordIndex) :
    S.ActsViaResidueEval (S.coordDerivationScaled M p) (S.coordDerivation p) ∧ ∀ i, S.coordDerivationScaled M p (S.scaledParam M i) = 0 := by
  have hex := (hDer.2.1 M hM).1 p
  unfold coordDerivationScaled; rw [dif_pos hex]; exact hex.choose_spec

theorem scaledParamDerivation_actsViaResidueEval_zero_and_apply_omega {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.ActsViaResidueEval (S.scaledParamDerivation M i) 0 ∧ ∀ j, S.scaledParamDerivation M i (S.scaledParam M j) = if i = j then 1 else 0 := by
  have hex := (hDer.2.1 M hM).2.1 i
  unfold scaledParamDerivation; rw [dif_pos hex]; exact hex.choose_spec

theorem coordDerivationScaled_apply_of_mem_liftFieldAlgClosure {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p : S.CoordIndex) {f : E} (hf : f ∈ S.liftFieldAlgClosure) :
    S.coordDerivationScaled M p f = S.residueEvalInv (derivationToFun (S.coordDerivation p) (S.residueEval f)) ∧ S.coordDerivationScaled M p f ∈ S.liftFieldAlgClosure := by
  obtain ⟨h1, h2⟩ := (coordDerivationScaled_actsViaResidueEval_and_apply_omega hS hL1 hDer hM p).1 f hf
  refine ⟨?_, h1⟩
  rw [← h2, lift_eval hS hL1 h1]

theorem scaledParamDerivation_eq_zero_of_mem_liftFieldAlgClosure {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) {f : E} (hf : f ∈ S.liftFieldAlgClosure) :
    S.scaledParamDerivation M i f = 0 := by
  obtain ⟨h1, h2⟩ := (scaledParamDerivation_actsViaResidueEval_zero_and_apply_omega hS hL1 hDer hM i).1 f hf
  refine eval_injOn_liftFieldAlgClosure hS hL1 _ h1 _ zero_mem_coefficientField ?_
  rw [h2, ChartDerivationExponent.derivationToFun_zero_derivation, eval_zero hS]

theorem residueCoordLift_mem_liftFieldAlgClosure (p : S.CoordIndex) : S.residueCoordLift p ∈ S.liftFieldAlgClosure :=
  ⟨O_le_Osh hS (residueCoordLift_and_inv_mem_O hS p).1,
    isAlgebraic_algebraMap (⟨S.residueCoordLift p, IntermediateField.subset_adjoin k _ ⟨p, rfl⟩⟩ : S.liftField)⟩

theorem coordDerivationScaled_apply_residueCoordLift {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p p' : S.CoordIndex) :
    S.coordDerivationScaled M p (S.residueCoordLift p') = if p = p' then (if p.isLeft then S.residueCoordLift p else 1) else 0 := by
  rw [(coordDerivationScaled_apply_of_mem_liftFieldAlgClosure hS hL1 hDer hM p (residueCoordLift_mem_liftFieldAlgClosure hS hL1 hDer p')).1, eval_residueCoordLift hS,
    derivationToFun_eq_apply _ (residueCoord_mem_algebraicClosure hS p'), hDer.1 p p' ⟨_, residueCoord_mem_algebraicClosure hS p'⟩ rfl]
  split_ifs with h1 h2
  · rw [hDer.2.2 p]
  · exact lift_one hS hL1
  · exact lift_zero hS hL1

theorem derivation_apply_residueCoordLift (X : Derivation k E E) (p : S.CoordIndex) :
    X (S.residueCoordLift p) = Statement.derivCoordCoeff S X p * (if p.isLeft then S.residueCoordLift p else 1) := by
  rcases p with i | j | q
  · have hne : S.monomialCoordLift i ≠ 0 := residueCoordLift_ne_zero hS (.inl i) ((isMonomialFrame_frame hS).valueCoord_ne_zero i)
    show X (S.monomialCoordLift i) = X (S.monomialCoordLift i) / S.monomialCoordLift i * S.monomialCoordLift i
    rw [div_mul_cancel₀ _ hne]
  · show X (S.transcendentalCoordLift j) = X (S.transcendentalCoordLift j) * 1; rw [mul_one]
  · show X (S.towerCoordLift q) = X (S.towerCoordLift q) * 1; rw [mul_one]

theorem derivation_eq_sum_coordDerivationScaled_add_sum_scaledParamDerivation (X : Derivation k E E) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    X = (∑ p, Statement.derivCoordCoeff S X p • S.coordDerivationScaled M p) + ∑ i, X (S.scaledParam M i) • S.scaledParamDerivation M i := by
  rw [← sub_eq_zero]
  apply (hDer.2.1 M hM).2.2
  · intro p'
    rw [Derivation.sub_apply, Derivation.add_apply, Curves.Local.Derivations.derivation_finset_sum_apply, Curves.Local.Derivations.derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
    have h2 : ∑ i, X (S.scaledParam M i) * S.scaledParamDerivation M i (S.residueCoordLift p') = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [scaledParamDerivation_eq_zero_of_mem_liftFieldAlgClosure hS hL1 hDer hM i (residueCoordLift_mem_liftFieldAlgClosure hS hL1 hDer p'), mul_zero]
    have h1 : ∑ p, Statement.derivCoordCoeff S X p * S.coordDerivationScaled M p (S.residueCoordLift p') =
        Statement.derivCoordCoeff S X p' * (if p'.isLeft then S.residueCoordLift p' else 1) := by
      rw [Finset.sum_eq_single p', coordDerivationScaled_apply_residueCoordLift hS hL1 hDer hM, if_pos rfl]
      · intro p _ hp; rw [coordDerivationScaled_apply_residueCoordLift hS hL1 hDer hM, if_neg hp, mul_zero]
      · simp
    rw [h1, h2, add_zero, derivation_apply_residueCoordLift hS hL1 hDer, sub_self]
  · intro j
    rw [Derivation.sub_apply, Derivation.add_apply, Curves.Local.Derivations.derivation_finset_sum_apply, Curves.Local.Derivations.derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
    have h1 : ∑ p, Statement.derivCoordCoeff S X p * S.coordDerivationScaled M p (S.scaledParam M j) = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [(coordDerivationScaled_actsViaResidueEval_and_apply_omega hS hL1 hDer hM p).2 j, mul_zero]
    have h2 : ∑ i, X (S.scaledParam M i) * S.scaledParamDerivation M i (S.scaledParam M j) = X (S.scaledParam M j) := by
      rw [Finset.sum_eq_single j]
      · rw [(scaledParamDerivation_actsViaResidueEval_zero_and_apply_omega hS hL1 hDer hM j).2 j, if_pos rfl, mul_one]
      · intro i _ hi; rw [(scaledParamDerivation_actsViaResidueEval_zero_and_apply_omega hS hL1 hDer hM i).2 j, if_neg hi, mul_zero]
      · simp
    rw [h1, h2, zero_add, sub_self]

end Der

end Foliation.AllRanks.Local.RuleLists.ExpansionFormula
