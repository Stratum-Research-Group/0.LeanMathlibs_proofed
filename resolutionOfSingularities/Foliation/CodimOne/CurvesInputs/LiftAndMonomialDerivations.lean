import Foliation.CodimOne.CurvesInputs.EvaluationOnSharpRing
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.ChartConstantInValueGroup
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation CodimOne.CurvesInputs StrictHenselianSetting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace DerivationFormula

variable {S : StrictHenselianSetting k Ω E}

section Up
variable (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S)
include hS hL1

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_injOn_liftFieldAlgClosure : ∀ a ∈ S.liftFieldAlgClosure, ∀ b ∈ S.liftFieldAlgClosure, S.residueEval a = S.residueEval b → a = b := hL1.2.2.2.2.1

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_intermediateField_eq_liftFieldAlgClosure : ∃ L : IntermediateField k E, (L : Set E) = S.liftFieldAlgClosure := hL1.2.2.2.1

theorem _root_.Foliation.CodimOne.CurvesInputs.up_spec_of_mem_Ka {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a := by
  obtain ⟨h, hh, he⟩ := hL1.2.2.2.2.2.1 a ha
  exact up_spec_of_mem_ev_image_liftFieldAlgClosure ⟨h, hh, he⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.up_ev_of_mem_liftFieldAlgClosure' {b : E} (hb : b ∈ S.liftFieldAlgClosure) : S.residueEvalInv (S.residueEval b) = b := up_ev_eq_of_ev_injOn_liftFieldAlgClosure (CodimOne.CurvesInputs.ev_injOn_liftFieldAlgClosure hS hL1) hb

theorem _root_.Foliation.CodimOne.CurvesInputs.mul_mem_liftFieldAlgClosure' {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a * b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_eq_liftFieldAlgClosure hS hL1
  rw [← hL] at ha hb ⊢; exact L.mul_mem ha hb

theorem _root_.Foliation.CodimOne.CurvesInputs.add_mem_liftFieldAlgClosure' {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a + b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_eq_liftFieldAlgClosure hS hL1
  rw [← hL] at ha hb ⊢; exact L.add_mem ha hb

theorem _root_.Foliation.CodimOne.CurvesInputs.inv_mem_liftFieldAlgClosure'' {a : E} (ha : a ∈ S.liftFieldAlgClosure) : a⁻¹ ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_eq_liftFieldAlgClosure hS hL1
  rw [← hL] at ha ⊢; exact L.inv_mem ha

theorem _root_.Foliation.CodimOne.CurvesInputs.algebraMap_mem_liftFieldAlgClosure' (c : k) : algebraMap k E c ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := CodimOne.CurvesInputs.exists_intermediateField_eq_liftFieldAlgClosure hS hL1
  rw [← hL]; exact L.algebraMap_mem c

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_Osh_of_mem_liftFieldAlgClosure {a : E} (ha : a ∈ S.liftFieldAlgClosure) : a ∈ S.strictHenselization := ha.1

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_mem_Ka_of_mem_liftFieldAlgClosure {a : E} (ha : a ∈ S.liftFieldAlgClosure) : S.residueEval a ∈ algClosureInCompletion S.residueField := hS.residueEval_mem a ha.1

theorem _root_.Foliation.CodimOne.CurvesInputs.up_mul_of_mem_Ka' {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a * b) = S.residueEvalInv a * S.residueEvalInv b := by
  obtain ⟨h1, h2⟩ := up_spec_of_mem_Ka hS hL1 ha
  obtain ⟨h3, h4⟩ := up_spec_of_mem_Ka hS hL1 hb
  obtain ⟨h5, h6⟩ := up_spec_of_mem_Ka hS hL1 ((algClosureInCompletion S.residueField).mul_mem ha hb)
  refine CodimOne.CurvesInputs.ev_injOn_liftFieldAlgClosure hS hL1 _ h5 _ (CodimOne.CurvesInputs.mul_mem_liftFieldAlgClosure' hS hL1 h1 h3) ?_
  rw [h6, hS.residueEval_mul _ h1.1 _ h3.1, h2, h4]

theorem _root_.Foliation.CodimOne.CurvesInputs.up_add_of_mem_Ka' {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a + b) = S.residueEvalInv a + S.residueEvalInv b := by
  obtain ⟨h1, h2⟩ := up_spec_of_mem_Ka hS hL1 ha
  obtain ⟨h3, h4⟩ := up_spec_of_mem_Ka hS hL1 hb
  obtain ⟨h5, h6⟩ := up_spec_of_mem_Ka hS hL1 ((algClosureInCompletion S.residueField).add_mem ha hb)
  refine CodimOne.CurvesInputs.ev_injOn_liftFieldAlgClosure hS hL1 _ h5 _ (CodimOne.CurvesInputs.add_mem_liftFieldAlgClosure' hS hL1 h1 h3) ?_
  rw [h6, hS.residueEval_add _ h1.1 _ h3.1, h2, h4]

theorem _root_.Foliation.CodimOne.CurvesInputs.up_algebraMap (c : k) : S.residueEvalInv (algebraMap k Ω c) = algebraMap k E c := by
  have := CodimOne.CurvesInputs.up_ev_of_mem_liftFieldAlgClosure' hS hL1 (CodimOne.CurvesInputs.algebraMap_mem_liftFieldAlgClosure' hS hL1 c)
  rwa [hS.residueEval_algebraMap] at this

theorem _root_.Foliation.CodimOne.CurvesInputs.up_ratCast (q : ℚ) : S.residueEvalInv (q : Ω) = (q : E) := by
  have := CodimOne.CurvesInputs.up_algebraMap hS hL1 (q : k)
  rwa [map_ratCast, map_ratCast] at this

theorem _root_.Foliation.CodimOne.CurvesInputs.up_zero : S.residueEvalInv (0 : Ω) = 0 := by
  have := CodimOne.CurvesInputs.up_algebraMap hS hL1 0; rwa [map_zero, map_zero] at this

theorem _root_.Foliation.CodimOne.CurvesInputs.up_finsetSum_of_mem_Ka {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (∑ i ∈ s, f i) = ∑ i ∈ s, S.residueEvalInv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CodimOne.CurvesInputs.up_zero hS hL1]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      up_add_of_mem_Ka' hS hL1 (hf i (Finset.mem_insert_self _ _)) (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem _root_.Foliation.CodimOne.CurvesInputs.up_sub_of_mem_Ka {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a - b) = S.residueEvalInv a - S.residueEvalInv b := by
  have := up_add_of_mem_Ka' hS hL1 ((algClosureInCompletion S.residueField).sub_mem ha hb) hb
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem _root_.Foliation.CodimOne.CurvesInputs.X_mem_liftFieldAlgClosure_and_ev_X {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial γ ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.liftedMonomial γ) = S.frame.valuePow γ :=
  up_spec_of_mem_Ka hS hL1 ((isMonomialFrame_of_isStdRg' hS).valuePow_mem _ hγ)

theorem _root_.Foliation.CodimOne.CurvesInputs.X_add_of_mem_divisibleValueGroup {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (γ + δ) = S.liftedMonomial γ * S.liftedMonomial δ := by
  unfold liftedMonomial
  rw [(isMonomialFrame_of_isStdRg' hS).valuePow_add γ hγ δ hδ, up_mul_of_mem_Ka' hS hL1 ((isMonomialFrame_of_isStdRg' hS).valuePow_mem _ hγ) ((isMonomialFrame_of_isStdRg' hS).valuePow_mem _ hδ)]

theorem _root_.Foliation.CodimOne.CurvesInputs.X_zero : S.liftedMonomial 0 = 1 := by
  unfold liftedMonomial
  rw [Local.Derivations.xpow_zero (isMonomialFrame_of_isStdRg' hS)]
  have := CodimOne.CurvesInputs.up_ev_of_mem_liftFieldAlgClosure' hS hL1 (CodimOne.CurvesInputs.one_mem_liftFieldAlgClosure' hS); rwa [CodimOne.CurvesInputs.ev_one hS] at this

theorem _root_.Foliation.CodimOne.CurvesInputs.X_ne_zero_of_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial γ ≠ 0 := by
  intro h0
  have := (X_mem_liftFieldAlgClosure_and_ev_X hS hL1 hγ).2
  rw [h0, CodimOne.CurvesInputs.ev_zero hS] at this
  exact (isMonomialFrame_of_isStdRg' hS).valuePow_ne_zero _ hγ this.symm

theorem _root_.Foliation.CodimOne.CurvesInputs.X_neg_of_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (-γ) = (S.liftedMonomial γ)⁻¹ := by
  have h := CodimOne.CurvesInputs.X_add_of_mem_divisibleValueGroup hS hL1 hγ (neg_mem hγ)
  rw [add_neg_cancel, CodimOne.CurvesInputs.X_zero hS hL1] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem _root_.Foliation.CodimOne.CurvesInputs.X_sub_of_mem_divisibleValueGroup {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (γ - δ) = S.liftedMonomial γ / S.liftedMonomial δ := by
  rw [sub_eq_add_neg, CodimOne.CurvesInputs.X_add_of_mem_divisibleValueGroup hS hL1 hγ (neg_mem hδ), X_neg_of_mem_divisibleValueGroup hS hL1 hδ, div_eq_mul_inv]

theorem _root_.Foliation.CodimOne.CurvesInputs.up_mem_chartRing_of_mem_chart_topRing {c : TowerChart S.frame S.extendedTower} (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) {a : Ω} (ha : a ∈ c.stageRing S.extendedTower.numBlocks) :
    S.residueEvalInv a ∈ S.chartRing c := by
  have hK : a ∈ algClosureInCompletion S.residueField := by
    have := ((h7 S.extendedTower (CodimOne.CurvesInputs.isTower_of_isStdRg hS) c hc).2 S.extendedTower.numBlocks le_rfl).1 ha
    rw [← tower_L_top_eq_Ka hS]; exact this.1
  obtain ⟨h1, h2⟩ := up_spec_of_mem_Ka hS hL1 hK
  exact ⟨h1, by rw [h2]; exact ha⟩

end Up

section Der
variable (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S)
include hS hL1 hDer

theorem _root_.Foliation.CodimOne.CurvesInputs.coordDerivationScaled_spec {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p : S.CoordIndex) :
    S.ActsViaResidueEval (S.coordDerivationScaled M p) (S.coordDerivation p) ∧ ∀ i, S.coordDerivationScaled M p (S.scaledParam M i) = 0 := by
  have hex := (hDer.2.1 M hM).1 p
  unfold coordDerivationScaled; rw [dif_pos hex]; exact hex.choose_spec

theorem _root_.Foliation.CodimOne.CurvesInputs.scaledParamDerivation_spec {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.ActsViaResidueEval (S.scaledParamDerivation M i) 0 ∧ ∀ j, S.scaledParamDerivation M i (S.scaledParam M j) = if i = j then 1 else 0 := by
  have hex := (hDer.2.1 M hM).2.1 i
  unfold scaledParamDerivation; rw [dif_pos hex]; exact hex.choose_spec

theorem _root_.Foliation.CodimOne.CurvesInputs.coordDerivationScaled_apply_of_mem_liftFieldAlgClosure {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p : S.CoordIndex) {f : E} (hf : f ∈ S.liftFieldAlgClosure) :
    S.coordDerivationScaled M p f = S.residueEvalInv (derivationToFun (S.coordDerivation p) (S.residueEval f)) ∧ S.coordDerivationScaled M p f ∈ S.liftFieldAlgClosure := by
  obtain ⟨h1, h2⟩ := (CodimOne.CurvesInputs.coordDerivationScaled_spec hS hL1 hDer hM p).1 f hf
  refine ⟨?_, h1⟩
  rw [← h2, CodimOne.CurvesInputs.up_ev_of_mem_liftFieldAlgClosure' hS hL1 h1]

theorem _root_.Foliation.CodimOne.CurvesInputs.scaledParamDerivation_apply_of_mem_liftFieldAlgClosure {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) {f : E} (hf : f ∈ S.liftFieldAlgClosure) :
    S.scaledParamDerivation M i f = 0 := by
  obtain ⟨h1, h2⟩ := (CodimOne.CurvesInputs.scaledParamDerivation_spec hS hL1 hDer hM i).1 f hf
  refine CodimOne.CurvesInputs.ev_injOn_liftFieldAlgClosure hS hL1 _ h1 _ CodimOne.CurvesInputs.zero_mem_liftFieldAlgClosure' ?_
  rw [h2, CodimOne.CurvesInputs.derivationToFun_zero_derivation, CodimOne.CurvesInputs.ev_zero hS]

theorem _root_.Foliation.CodimOne.CurvesInputs.residueCoordLift_mem_liftFieldAlgClosure (p : S.CoordIndex) : S.residueCoordLift p ∈ S.liftFieldAlgClosure :=
  ⟨hS.kummerNormalization_le (CodimOne.CurvesInputs.O_le_Osharp hS (residueCoordLift_mem_O_and_inv_mem_O hS p).1),
    isAlgebraic_algebraMap (⟨S.residueCoordLift p, IntermediateField.subset_adjoin k _ ⟨p, rfl⟩⟩ : S.liftField)⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.coordDerivationScaled_residueCoordLift {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p p' : S.CoordIndex) :
    S.coordDerivationScaled M p (S.residueCoordLift p') = if p = p' then (if p.isLeft then S.residueCoordLift p else 1) else 0 := by
  rw [(CodimOne.CurvesInputs.coordDerivationScaled_apply_of_mem_liftFieldAlgClosure hS hL1 hDer hM p (CodimOne.CurvesInputs.residueCoordLift_mem_liftFieldAlgClosure hS hL1 hDer p')).1, ev_residueCoordLift_eq_residueCoord hS,
    derivationToFun_eq_apply _ (residueCoord_mem_Ka hS p'), hDer.1 p p' ⟨_, residueCoord_mem_Ka hS p'⟩ rfl]
  split_ifs with h1 h2
  · rw [hDer.2.2 p]
  · have := CodimOne.CurvesInputs.up_algebraMap hS hL1 (1 : k); rwa [map_one, map_one] at this
  · exact CodimOne.CurvesInputs.up_zero hS hL1

theorem _root_.Foliation.CodimOne.CurvesInputs.normalizedDerivation_residueCoordLift (p : S.CoordIndex) :
    S.normalizedDerivation (S.residueCoordLift p) = S.derivCoordCoeff p * (if p.isLeft then S.residueCoordLift p else 1) := by
  rcases p with i | j | q
  · have hne : S.monomialCoordLift i ≠ 0 := CodimOne.CurvesInputs.residueCoordLift_ne_zero hS (.inl i) ((isMonomialFrame_of_isStdRg' hS).valueCoord_ne_zero i)
    show S.normalizedDerivation (S.monomialCoordLift i) = S.normalizedDerivation (S.monomialCoordLift i) / S.monomialCoordLift i * S.monomialCoordLift i
    rw [div_mul_cancel₀ _ hne]
  · show S.normalizedDerivation (S.transcendentalCoordLift j) = S.normalizedDerivation (S.transcendentalCoordLift j) * 1; rw [mul_one]
  · show S.normalizedDerivation (S.towerCoordLift q) = S.normalizedDerivation (S.towerCoordLift q) * 1; rw [mul_one]

theorem _root_.Foliation.CodimOne.CurvesInputs.normalizedDerivation_eq_sum_coordDerivationScaled_add_sum_scaledParamDerivation {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    S.normalizedDerivation = (∑ p, S.derivCoordCoeff p • S.coordDerivationScaled M p) + ∑ i, S.normalizedDerivation (S.scaledParam M i) • S.scaledParamDerivation M i := by
  rw [← sub_eq_zero]
  apply (hDer.2.1 M hM).2.2
  · intro p'
    rw [Derivation.sub_apply, Derivation.add_apply, Local.Derivations.derivation_finset_sum_apply, Local.Derivations.derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
    have h2 : ∑ i, S.normalizedDerivation (S.scaledParam M i) * S.scaledParamDerivation M i (S.residueCoordLift p') = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [scaledParamDerivation_apply_of_mem_liftFieldAlgClosure hS hL1 hDer hM i (CodimOne.CurvesInputs.residueCoordLift_mem_liftFieldAlgClosure hS hL1 hDer p'), mul_zero]
    have h1 : ∑ p, S.derivCoordCoeff p * S.coordDerivationScaled M p (S.residueCoordLift p') =
        S.derivCoordCoeff p' * (if p'.isLeft then S.residueCoordLift p' else 1) := by
      rw [Finset.sum_eq_single p', CodimOne.CurvesInputs.coordDerivationScaled_residueCoordLift hS hL1 hDer hM, if_pos rfl]
      · intro p _ hp; rw [CodimOne.CurvesInputs.coordDerivationScaled_residueCoordLift hS hL1 hDer hM, if_neg hp, mul_zero]
      · simp
    rw [h1, h2, add_zero, CodimOne.CurvesInputs.normalizedDerivation_residueCoordLift hS hL1 hDer, sub_self]
  · intro j
    rw [Derivation.sub_apply, Derivation.add_apply, Local.Derivations.derivation_finset_sum_apply, Local.Derivations.derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
    have h1 : ∑ p, S.derivCoordCoeff p * S.coordDerivationScaled M p (S.scaledParam M j) = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [(CodimOne.CurvesInputs.coordDerivationScaled_spec hS hL1 hDer hM p).2 j, mul_zero]
    have h2 : ∑ i, S.normalizedDerivation (S.scaledParam M i) * S.scaledParamDerivation M i (S.scaledParam M j) = S.normalizedDerivation (S.scaledParam M j) := by
      rw [Finset.sum_eq_single j]
      · rw [(CodimOne.CurvesInputs.scaledParamDerivation_spec hS hL1 hDer hM j).2 j, if_pos rfl, mul_one]
      · intro i _ hi; rw [(CodimOne.CurvesInputs.scaledParamDerivation_spec hS hL1 hDer hM i).2 j, if_neg hi, mul_zero]
      · simp
    rw [h1, h2, zero_add, sub_self]

end Der

end DerivationFormula

end Foliation.Curves.LocalToGlobal
