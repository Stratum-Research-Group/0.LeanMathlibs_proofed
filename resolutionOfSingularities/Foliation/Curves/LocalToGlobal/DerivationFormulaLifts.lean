import Foliation.Curves.LocalToGlobal.ResidueDerivationConnection
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation ChartDerivationExponent StrictHenselianSetting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace DerivationFormula

variable {S : StrictHenselianSetting k Ω E}

section Up
variable (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S)
include hS hL1

theorem ev_injOn_liftFieldAlgClosure : ∀ a ∈ S.liftFieldAlgClosure, ∀ b ∈ S.liftFieldAlgClosure, S.residueEval a = S.residueEval b → a = b := hL1.2.2.2.2.1

theorem exists_intermediateField_eq_liftFieldAlgClosure : ∃ L : IntermediateField k E, (L : Set E) = S.liftFieldAlgClosure := hL1.2.2.2.1

theorem up_spec {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a := by
  obtain ⟨h, hh, he⟩ := hL1.2.2.2.2.2.1 a ha
  exact residueEvalInv_spec ⟨h, hh, he⟩

theorem up_ev {b : E} (hb : b ∈ S.liftFieldAlgClosure) : S.residueEvalInv (S.residueEval b) = b := residueEvalInv_residueEval (ev_injOn_liftFieldAlgClosure hS hL1) hb

theorem mul_mem_liftFieldAlgClosure {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a * b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := DerivationFormula.exists_intermediateField_eq_liftFieldAlgClosure hS hL1
  rw [← hL] at ha hb ⊢; exact L.mul_mem ha hb

theorem add_mem_liftFieldAlgClosure {a b : E} (ha : a ∈ S.liftFieldAlgClosure) (hb : b ∈ S.liftFieldAlgClosure) : a + b ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := DerivationFormula.exists_intermediateField_eq_liftFieldAlgClosure hS hL1
  rw [← hL] at ha hb ⊢; exact L.add_mem ha hb

theorem inv_mem_liftFieldAlgClosure {a : E} (ha : a ∈ S.liftFieldAlgClosure) : a⁻¹ ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := DerivationFormula.exists_intermediateField_eq_liftFieldAlgClosure hS hL1
  rw [← hL] at ha ⊢; exact L.inv_mem ha

theorem algebraMap_mem_liftFieldAlgClosure (c : k) : algebraMap k E c ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := DerivationFormula.exists_intermediateField_eq_liftFieldAlgClosure hS hL1
  rw [← hL]; exact L.algebraMap_mem c

theorem mem_Osh_of_mem_liftFieldAlgClosure {a : E} (ha : a ∈ S.liftFieldAlgClosure) : a ∈ S.strictHenselization := ha.1

theorem ev_mem_Ka_of_mem_liftFieldAlgClosure {a : E} (ha : a ∈ S.liftFieldAlgClosure) : S.residueEval a ∈ algClosureInCompletion S.residueField := hS.residueEval_mem a ha.1

theorem up_mul {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a * b) = S.residueEvalInv a * S.residueEvalInv b := by
  obtain ⟨h1, h2⟩ := DerivationFormula.up_spec hS hL1 ha
  obtain ⟨h3, h4⟩ := DerivationFormula.up_spec hS hL1 hb
  obtain ⟨h5, h6⟩ := DerivationFormula.up_spec hS hL1 ((algClosureInCompletion S.residueField).mul_mem ha hb)
  refine ev_injOn_liftFieldAlgClosure hS hL1 _ h5 _ (DerivationFormula.mul_mem_liftFieldAlgClosure hS hL1 h1 h3) ?_
  rw [h6, hS.residueEval_mul _ h1.1 _ h3.1, h2, h4]

theorem up_add {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a + b) = S.residueEvalInv a + S.residueEvalInv b := by
  obtain ⟨h1, h2⟩ := DerivationFormula.up_spec hS hL1 ha
  obtain ⟨h3, h4⟩ := DerivationFormula.up_spec hS hL1 hb
  obtain ⟨h5, h6⟩ := DerivationFormula.up_spec hS hL1 ((algClosureInCompletion S.residueField).add_mem ha hb)
  refine ev_injOn_liftFieldAlgClosure hS hL1 _ h5 _ (DerivationFormula.add_mem_liftFieldAlgClosure hS hL1 h1 h3) ?_
  rw [h6, hS.residueEval_add _ h1.1 _ h3.1, h2, h4]

theorem up_algebraMap (c : k) : S.residueEvalInv (algebraMap k Ω c) = algebraMap k E c := by
  have := DerivationFormula.up_ev hS hL1 (DerivationFormula.algebraMap_mem_liftFieldAlgClosure hS hL1 c)
  rwa [hS.residueEval_algebraMap] at this

theorem up_ratCast (q : ℚ) : S.residueEvalInv (q : Ω) = (q : E) := by
  have := DerivationFormula.up_algebraMap hS hL1 (q : k)
  rwa [map_ratCast, map_ratCast] at this

theorem up_zero : S.residueEvalInv (0 : Ω) = 0 := by
  have := DerivationFormula.up_algebraMap hS hL1 0; rwa [map_zero, map_zero] at this

theorem up_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ algClosureInCompletion S.residueField) :
    S.residueEvalInv (∑ i ∈ s, f i) = ∑ i ∈ s, S.residueEvalInv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [DerivationFormula.up_zero hS hL1]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      DerivationFormula.up_add hS hL1 (hf i (Finset.mem_insert_self _ _)) (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem up_sub {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) : S.residueEvalInv (a - b) = S.residueEvalInv a - S.residueEvalInv b := by
  have := DerivationFormula.up_add hS hL1 ((algClosureInCompletion S.residueField).sub_mem ha hb) hb
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem _root_.Foliation.Curves.LocalToGlobal.liftedMonomial_spec {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial γ ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.liftedMonomial γ) = S.frame.valuePow γ :=
  DerivationFormula.up_spec hS hL1 ((ChartDerivationExponent.isMonomialFrame_Fr hS).valuePow_mem _ hγ)

theorem X_add {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (γ + δ) = S.liftedMonomial γ * S.liftedMonomial δ := by
  unfold liftedMonomial
  rw [(ChartDerivationExponent.isMonomialFrame_Fr hS).valuePow_add γ hγ δ hδ, DerivationFormula.up_mul hS hL1 ((ChartDerivationExponent.isMonomialFrame_Fr hS).valuePow_mem _ hγ) ((ChartDerivationExponent.isMonomialFrame_Fr hS).valuePow_mem _ hδ)]

theorem X_zero : S.liftedMonomial 0 = 1 := by
  unfold liftedMonomial
  rw [Local.Derivations.xpow_zero (ChartDerivationExponent.isMonomialFrame_Fr hS)]
  have := DerivationFormula.up_ev hS hL1 (one_mem_coefficientField hS); rwa [residueEval_one hS] at this

theorem X_ne_zero {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial γ ≠ 0 := by
  intro h0
  have := (liftedMonomial_spec hS hL1 hγ).2
  rw [h0, residueEval_zero hS] at this
  exact (ChartDerivationExponent.isMonomialFrame_Fr hS).valuePow_ne_zero _ hγ this.symm

theorem X_neg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (-γ) = (S.liftedMonomial γ)⁻¹ := by
  have h := DerivationFormula.X_add hS hL1 hγ (neg_mem hγ)
  rw [add_neg_cancel, DerivationFormula.X_zero hS hL1] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem X_sub {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) (hδ : δ ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (γ - δ) = S.liftedMonomial γ / S.liftedMonomial δ := by
  rw [sub_eq_add_neg, DerivationFormula.X_add hS hL1 hγ (neg_mem hδ), DerivationFormula.X_neg hS hL1 hδ, div_eq_mul_inv]

theorem up_mem_chartRing {c : TowerChart S.frame S.extendedTower} (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) {a : Ω} (ha : a ∈ c.stageRing S.extendedTower.numBlocks) :
    S.residueEvalInv a ∈ S.chartRing c := by
  have hK : a ∈ algClosureInCompletion S.residueField := by
    have := ((h7 S.extendedTower (ChartDerivationExponent.isTower_T' hS) c hc).2 S.extendedTower.numBlocks le_rfl).1 ha
    rw [← towerTop_eq_Ka hS]; exact this.1
  obtain ⟨h1, h2⟩ := DerivationFormula.up_spec hS hL1 hK
  exact ⟨h1, by rw [h2]; exact ha⟩

end Up

section Der
variable (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S)
include hS hL1 hDer

theorem coordDerivationScaled_spec {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p : S.CoordIndex) :
    S.ActsViaResidueEval (S.coordDerivationScaled M p) (S.coordDerivation p) ∧ ∀ i, S.coordDerivationScaled M p (S.scaledParam M i) = 0 := by
  have hex := (hDer.2.1 M hM).1 p
  unfold coordDerivationScaled; rw [dif_pos hex]; exact hex.choose_spec

theorem scaledParamDerivation_spec {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.ActsViaResidueEval (S.scaledParamDerivation M i) 0 ∧ ∀ j, S.scaledParamDerivation M i (S.scaledParam M j) = if i = j then 1 else 0 := by
  have hex := (hDer.2.1 M hM).2.1 i
  unfold scaledParamDerivation; rw [dif_pos hex]; exact hex.choose_spec

theorem coordDerivationScaled_apply_of_mem_liftFieldAlgClosure {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p : S.CoordIndex) {f : E} (hf : f ∈ S.liftFieldAlgClosure) :
    S.coordDerivationScaled M p f = S.residueEvalInv (derivationToFun (S.coordDerivation p) (S.residueEval f)) ∧ S.coordDerivationScaled M p f ∈ S.liftFieldAlgClosure := by
  obtain ⟨h1, h2⟩ := (DerivationFormula.coordDerivationScaled_spec hS hL1 hDer hM p).1 f hf
  refine ⟨?_, h1⟩
  rw [← h2, DerivationFormula.up_ev hS hL1 h1]

theorem scaledParamDerivation_eq_zero_of_mem_liftFieldAlgClosure {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) {f : E} (hf : f ∈ S.liftFieldAlgClosure) :
    S.scaledParamDerivation M i f = 0 := by
  obtain ⟨h1, h2⟩ := (DerivationFormula.scaledParamDerivation_spec hS hL1 hDer hM i).1 f hf
  refine ev_injOn_liftFieldAlgClosure hS hL1 _ h1 _ zero_mem_coefficientField ?_
  rw [h2, ChartDerivationExponent.derivationToFun_zero_derivation, residueEval_zero hS]

theorem residueCoordLift_mem_liftFieldAlgClosure (p : S.CoordIndex) : S.residueCoordLift p ∈ S.liftFieldAlgClosure :=
  ⟨hS.kummerNormalization_le (localRing_le_kummerNormalization hS (residueCoordLift_mem_localRing_and_inv_mem hS p).1),
    isAlgebraic_algebraMap (⟨S.residueCoordLift p, IntermediateField.subset_adjoin k _ ⟨p, rfl⟩⟩ : S.liftField)⟩

theorem coordDerivationScaled_residueCoordLift {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p p' : S.CoordIndex) :
    S.coordDerivationScaled M p (S.residueCoordLift p') = if p = p' then (if p.isLeft then S.residueCoordLift p else 1) else 0 := by
  rw [(coordDerivationScaled_apply_of_mem_liftFieldAlgClosure hS hL1 hDer hM p (residueCoordLift_mem_liftFieldAlgClosure hS hL1 hDer p')).1, residueEval_residueCoordLift hS,
    derivationToFun_eq_apply _ (residueCoord_mem_Ka hS p'), hDer.1 p p' ⟨_, residueCoord_mem_Ka hS p'⟩ rfl]
  split_ifs with h1 h2
  · rw [hDer.2.2 p]
  · have := DerivationFormula.up_algebraMap hS hL1 (1 : k); rwa [map_one, map_one] at this
  · exact DerivationFormula.up_zero hS hL1

theorem normalizedDerivation_residueCoordLift (p : S.CoordIndex) :
    S.normalizedDerivation (S.residueCoordLift p) = S.derivCoordCoeff p * (if p.isLeft then S.residueCoordLift p else 1) := by
  rcases p with i | j | q
  · have hne : S.monomialCoordLift i ≠ 0 := residueCoordLift_ne_zero hS (.inl i) ((ChartDerivationExponent.isMonomialFrame_Fr hS).valueCoord_ne_zero i)
    show S.normalizedDerivation (S.monomialCoordLift i) = S.normalizedDerivation (S.monomialCoordLift i) / S.monomialCoordLift i * S.monomialCoordLift i
    rw [div_mul_cancel₀ _ hne]
  · show S.normalizedDerivation (S.transcendentalCoordLift j) = S.normalizedDerivation (S.transcendentalCoordLift j) * 1; rw [mul_one]
  · show S.normalizedDerivation (S.towerCoordLift q) = S.normalizedDerivation (S.towerCoordLift q) * 1; rw [mul_one]

theorem normalizedDerivation_eq_sum_coordDerivationScaled_scaledParamDerivation {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    S.normalizedDerivation = (∑ p, S.derivCoordCoeff p • S.coordDerivationScaled M p) + ∑ i, S.normalizedDerivation (S.scaledParam M i) • S.scaledParamDerivation M i := by
  rw [← sub_eq_zero]
  apply (hDer.2.1 M hM).2.2
  · intro p'
    rw [Derivation.sub_apply, Derivation.add_apply, Local.Derivations.derivation_finset_sum_apply, Local.Derivations.derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
    have h2 : ∑ i, S.normalizedDerivation (S.scaledParam M i) * S.scaledParamDerivation M i (S.residueCoordLift p') = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [scaledParamDerivation_eq_zero_of_mem_liftFieldAlgClosure hS hL1 hDer hM i (residueCoordLift_mem_liftFieldAlgClosure hS hL1 hDer p'), mul_zero]
    have h1 : ∑ p, S.derivCoordCoeff p * S.coordDerivationScaled M p (S.residueCoordLift p') =
        S.derivCoordCoeff p' * (if p'.isLeft then S.residueCoordLift p' else 1) := by
      rw [Finset.sum_eq_single p', coordDerivationScaled_residueCoordLift hS hL1 hDer hM, if_pos rfl]
      · intro p _ hp; rw [coordDerivationScaled_residueCoordLift hS hL1 hDer hM, if_neg hp, mul_zero]
      · simp
    rw [h1, h2, add_zero, normalizedDerivation_residueCoordLift hS hL1 hDer, sub_self]
  · intro j
    rw [Derivation.sub_apply, Derivation.add_apply, Local.Derivations.derivation_finset_sum_apply, Local.Derivations.derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
    have h1 : ∑ p, S.derivCoordCoeff p * S.coordDerivationScaled M p (S.scaledParam M j) = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [(DerivationFormula.coordDerivationScaled_spec hS hL1 hDer hM p).2 j, mul_zero]
    have h2 : ∑ i, S.normalizedDerivation (S.scaledParam M i) * S.scaledParamDerivation M i (S.scaledParam M j) = S.normalizedDerivation (S.scaledParam M j) := by
      rw [Finset.sum_eq_single j]
      · rw [(DerivationFormula.scaledParamDerivation_spec hS hL1 hDer hM j).2 j, if_pos rfl, mul_one]
      · intro i _ hi; rw [(DerivationFormula.scaledParamDerivation_spec hS hL1 hDer hM i).2 j, if_neg hi, mul_zero]
      · simp
    rw [h1, h2, zero_add, sub_self]

end Der

end DerivationFormula

end Foliation.Curves.LocalToGlobal
