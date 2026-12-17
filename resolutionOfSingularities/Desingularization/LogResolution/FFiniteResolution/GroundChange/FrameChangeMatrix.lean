import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameRelationSeries
open MvPowerSeries Filter

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.AmbientFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedNullSubring.CoeffNormBounded

section
variable {m M1 : ℕ} {H : Type u} [NormedField H]

noncomputable def setYZeroHom : MvPowerSeries (Fin m ⊕ Fin M1) H →+* MvPowerSeries (Fin m) H :=
  (killCompl (R := H) (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1)).toRingHom

lemma coeff_setYZeroHom (f : MvPowerSeries (Fin m ⊕ Fin M1) H) (J : Fin m →₀ ℕ) :
    coeff J (setYZeroHom f) = coeff (Finsupp.mapDomain Sum.inl J) f := by
  simp [setYZeroHom, coeff_killCompl, Finsupp.embDomain_eq_mapDomain]

lemma restrictYZero_eq_setYZeroHom (f : MvPowerSeries (Fin m ⊕ Fin M1) H) : restrictYZero f = setYZeroHom f := by
  ext J; rw [coeff_setYZeroHom]; rfl

lemma setYZeroHom_frameCoordInl (l : Fin m) : setYZeroHom (frameCoordInl l : MvPowerSeries (Fin m ⊕ Fin M1) H) = frameCoord l := by
  unfold frameCoordInl frameCoord; split_ifs
  · exact map_one _
  · exact killCompl_X (R := H) (e := (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1)) l

lemma setYZeroHom_X_inr (r : Fin M1) : setYZeroHom (X (Sum.inr r) : MvPowerSeries (Fin m ⊕ Fin M1) H) = 0 :=
  killCompl_X_eq_zero (R := H) (e := (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1))
    (by rintro ⟨l, hl⟩; cases hl)

lemma setYZeroHom_C (c : H) : setYZeroHom (C c : MvPowerSeries (Fin m ⊕ Fin M1) H) = C c := killCompl_C (R := H) c

end

section
variable {p : ℕ} {E κ H : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] [NormedField H]
  (F : FrobeniusFiniteFrame p E κ) (τ : E →+* H)

lemma map_restrictYZero (A : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) :
    MvPowerSeries.map τ (restrictYZero A) = restrictYZero (MvPowerSeries.map τ A) := by
  ext J; rfl

lemma map_frameCoordInl (l : Fin F.m) :
    MvPowerSeries.map τ (frameCoordInl l : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) = frameCoordInl l := by
  unfold frameCoordInl; split_ifs <;> simp

lemma inv_matrix_map : (F.M.map τ)⁻¹ = F.M⁻¹.map τ := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_det_matrix F), Matrix.map_one _ (map_zero τ) (map_one τ)]

lemma map_frameLinearForms (j : Fin F.m ⊕ Fin F.M1) :
    MvPowerSeries.map τ (frameLinearForms F.M F.a j) = frameLinearForms (F.M.map τ) (F.a.map τ) j := by
  rcases j with l | r
  · simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, MvPowerSeries.map_C, map_frameCoordInl, inv_matrix_map,
      Matrix.map_apply]
  · simp only [frameLinearForms, Sum.elim_inr, map_add, map_sum, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X,
      map_frameCoordInl, inv_matrix_map, Matrix.map_apply]

lemma map_relationsAtZero (i : Fin F.nf) :
    MvPowerSeries.map τ (F.relationsAtZero i) = frameRelationSeries F τ (F.M.map τ) ((MvPowerSeries.map τ).comp F.alT) i := by
  unfold FrobeniusFiniteFrame.relationsAtZero FrobeniusFiniteFrame.relationSeries frameRelationSeries
  rw [map_restrictYZero, MvPolynomial.eval₂_comp_left]
  congr 2
  funext j
  exact map_frameLinearForms F τ j

theorem residueNormModXZeroSubOne_eq_residueNorm_map (g : MvPowerSeries (Fin F.m) H) :
    F.residueNormModXZeroSubOne τ g = residueNorm F τ (F.M.map τ) ((MvPowerSeries.map τ).comp F.alT) g := by
  unfold FrobeniusFiniteFrame.residueNormModXZeroSubOne residueNorm
  simp only [map_relationsAtZero]

end

section
variable {σ τ' : Type} [DecidableEq σ] [DecidableEq τ'] {H : Type u} [NormedField H] [IsUltrametricDist H]
  [CompleteSpace H] {w : σ → ℝ} {z : σ → MvPowerSeries τ' H}

lemma evalSubst_sum (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, CoeffNormBounded (z i) (w i)) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries σ H) (hf : ∀ i, WeightedCoeffTendstoZero w (f i)) :
    evalSubst (∑ i ∈ s, f i) z = ∑ i ∈ s, evalSubst (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evalSubst_C (z := z) (σ := σ) (0 : H)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      evalSubst_add hz (hf j) ((weightedNullSubring (H := H) hw).sum_mem fun i _ => hf i), ih]

set_option maxHeartbeats 600000 in
lemma evalSubst_sub (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, CoeffNormBounded (z i) (w i)) {A B : MvPowerSeries σ H}
    (hA : WeightedCoeffTendstoZero w A) (hB : WeightedCoeffTendstoZero w B) : evalSubst (A - B) z = evalSubst A z - evalSubst B z :=
  map_sub (evalRingHom hw hz) ⟨A, hA⟩ ⟨B, hB⟩

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m m' M1 : ℕ}

lemma monomialPow_sumElim_zero_mapDomain_inl (z : Fin m → MvPowerSeries (Fin m') H) (I : Fin m →₀ ℕ) :
    monomialPow (Sum.elim z (0 : Fin M1 → MvPowerSeries (Fin m') H)) (Finsupp.mapDomain Sum.inl I) = monomialPow z I := by
  unfold monomialPow
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

lemma monomialPow_sumElim_zero_of_inr_ne_zero (z : Fin m → MvPowerSeries (Fin m') H) (I : Fin m ⊕ Fin M1 →₀ ℕ) (r : Fin M1)
    (hr : I (Sum.inr r) ≠ 0) : monomialPow (Sum.elim z (0 : Fin M1 → MvPowerSeries (Fin m') H)) I = 0 := by
  unfold monomialPow Finsupp.prod
  refine Finset.prod_eq_zero (i := Sum.inr r) (Finsupp.mem_support_iff.2 hr) ?_
  simp [zero_pow hr]

variable [CompleteSpace H]

lemma evalSubst_sumElim_zero (A : MvPowerSeries (Fin m ⊕ Fin M1) H) (z : Fin m → MvPowerSeries (Fin m') H) :
    evalSubst A (Sum.elim z (0 : Fin M1 → MvPowerSeries (Fin m') H)) = evalSubst (setYZeroHom A) z := by
  ext J
  rw [coeff_evalSubst, coeff_evalSubst]
  have key : ∀ I : Fin m →₀ ℕ, coeff I (setYZeroHom A) * coeff J (monomialPow z I) =
      coeff (Finsupp.mapDomain Sum.inl I) A * coeff J (monomialPow (Sum.elim z (0 : Fin M1 → MvPowerSeries (Fin m') H)) (Finsupp.mapDomain Sum.inl I)) := by
    intro I; rw [coeff_setYZeroHom, monomialPow_sumElim_zero_mapDomain_inl]
  rw [tsum_congr key]
  refine (Function.Injective.tsum_eq (f := fun I => coeff I A * coeff J (monomialPow (Sum.elim z (0 : Fin M1 → MvPowerSeries (Fin m') H)) I))
    (Finsupp.mapDomain_injective Sum.inl_injective) ?_).symm
  intro I hI
  simp only [Function.mem_support] at hI
  have hsupp : (I.support : Set (Fin m ⊕ Fin M1)) ⊆ Set.range Sum.inl := by
    intro x hx
    rcases x with l | r
    · exact ⟨l, rfl⟩
    · exfalso
      have hr : I (Sum.inr r) ≠ 0 := Finsupp.mem_support_iff.1 hx
      exact hI (by rw [monomialPow_sumElim_zero_of_inr_ne_zero z I r hr, map_zero, mul_zero])
  exact ⟨_, Finsupp.mapDomain_comapDomain Sum.inl Sum.inl_injective I hsupp⟩

end

section
variable {p : ℕ} {E κ H : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] [NormedField H]
  [IsUltrametricDist H] (F : FrobeniusFiniteFrame p E κ) (τ : E →+* H) (B : Matrix (Fin F.m) (Fin F.m) H)

noncomputable def frameChangeMatrix : Matrix (Fin F.m) (Fin F.m) H := (F.M.map τ) * B⁻¹

noncomputable def changedLinearForms : Fin F.m → MvPowerSeries (Fin F.m) H := fun l => ∑ l', C (frameChangeMatrix F τ B l l') * frameCoord l'

noncomputable def invMatrixForms : Fin F.m → MvPowerSeries (Fin F.m) H := fun l => ∑ l', C (B⁻¹ l l') * frameCoord l'

noncomputable def changedPoint : Fin F.m ⊕ Fin F.M1 → MvPowerSeries (Fin F.m) H :=
  Sum.elim (changedLinearForms F τ B) (0 : Fin F.M1 → MvPowerSeries (Fin F.m) H)

def xWeight : Fin F.m ⊕ Fin F.M1 → ℝ := Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0)

lemma xWeight_nonneg : ∀ i, 0 ≤ xWeight F i := by rintro (l | r) <;> simp [xWeight]

variable {F τ B}

lemma matrix_zeroIndex_row (hBt : ∀ a l, a < l → B a l = 0) (hBd : ∀ a, B a a = τ (F.M a a)) (k : Fin F.m) :
    B (zeroIndex F) k = if k = zeroIndex F then 1 else 0 := by
  split_ifs with h
  · subst h; rw [hBd]; rw [show F.M (zeroIndex F) (zeroIndex F) = 1 from F.M00, map_one]
  · exact hBt _ _ (by rw [Fin.lt_def]; exact Nat.pos_of_ne_zero (val_ne_zero_of_ne_zeroIndex F h))

lemma det_ne_zero_of_lowerTriangular (hBt : ∀ a l, a < l → B a l = 0) (hBd : ∀ a, B a a = τ (F.M a a)) : B.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular B (fun i j h => hBt i j (OrderDual.toDual_lt_toDual.mp h))]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  rw [hBd]; exact (map_ne_zero τ).2 (F.diag i).2

lemma inv_zeroIndex_row (hBt : ∀ a l, a < l → B a l = 0) (hBd : ∀ a, B a a = τ (F.M a a)) (l : Fin F.m) :
    B⁻¹ (zeroIndex F) l = if l = zeroIndex F then 1 else 0 := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_lowerTriangular hBt hBd)
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv B hu) (zeroIndex F)) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [matrix_zeroIndex_row hBt hBd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [h]; simp only [eq_comm]

lemma frameChangeMatrix_zeroIndex_row (hBt : ∀ a l, a < l → B a l = 0) (hBd : ∀ a, B a a = τ (F.M a a)) (l : Fin F.m) :
    frameChangeMatrix F τ B (zeroIndex F) l = if l = zeroIndex F then 1 else 0 := by
  unfold frameChangeMatrix
  rw [Matrix.mul_apply]
  simp only [Matrix.map_apply, matrix_zeroIndex_apply, inv_zeroIndex_row hBt hBd, apply_ite τ, map_one, map_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma changedLinearForms_zeroIndex (hBt : ∀ a l, a < l → B a l = 0) (hBd : ∀ a, B a a = τ (F.M a a)) : changedLinearForms F τ B (zeroIndex F) = 1 := by
  unfold changedLinearForms
  rw [Finset.sum_eq_single (zeroIndex F)]
  · rw [frameChangeMatrix_zeroIndex_row hBt hBd, if_pos rfl, map_one, one_mul, frameCoord_zeroIndex]
  · intro l _ hl; rw [frameChangeMatrix_zeroIndex_row hBt hBd, if_neg hl, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_inv_matrix_mul_changedLinearForms (l : Fin F.m) : ∑ l', C (τ (F.M⁻¹ l l')) * changedLinearForms F τ B l' = invMatrixForms F B l := by
  simp only [changedLinearForms, invMatrixForms, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← map_sum]
  congr 2
  have hm : F.M⁻¹.map τ * frameChangeMatrix F τ B = B⁻¹ := by
    unfold frameChangeMatrix
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_det_matrix F),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  have := congrFun (congrFun hm l) k
  rw [Matrix.mul_apply] at this
  simpa [Matrix.map_apply] using this

lemma setYZeroHom_frameLinearForms_inl (l : Fin F.m) : setYZeroHom (frameLinearForms B (F.a.map τ) (Sum.inl l)) = invMatrixForms F B l := by
  simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, setYZeroHom_C, setYZeroHom_frameCoordInl, invMatrixForms]

lemma map_frameLinearForms_inl (l : Fin F.m) : MvPowerSeries.map τ (frameLinearForms F.M F.a (Sum.inl l)) =
    ∑ l', C (τ (F.M⁻¹ l l')) * frameCoordInl l' := by
  simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, MvPowerSeries.map_C, map_frameCoordInl]

lemma map_frameLinearForms_inr (r : Fin F.M1) : MvPowerSeries.map τ (frameLinearForms F.M F.a (Sum.inr r)) =
    X (Sum.inr r) + ∑ l, C (τ (F.a r l)) * MvPowerSeries.map τ (frameLinearForms F.M F.a (Sum.inl l)) := by
  simp only [frameLinearForms, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_mul, MvPowerSeries.map_C,
    MvPowerSeries.map_X, map_frameCoordInl]

variable [CompleteSpace H]

lemma coeffNormBounded_changedPoint (hQ : ∀ l l', ‖frameChangeMatrix F τ B l l'‖ ≤ 1) : ∀ i, CoeffNormBounded (changedPoint F τ B i) (xWeight F i) := by
  rintro (l | r)
  · exact coeffNormBounded_sum_C_mul_frameCoord F zero_le_one (hQ l)
  · intro J; simp [changedPoint, xWeight]

lemma weightedCoeffTendstoZero_xWeight_frameCoordInl (l : Fin F.m) : WeightedCoeffTendstoZero (xWeight F) (frameCoordInl l : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) := by
  by_cases h : l = zeroIndex F
  · rw [h, frameCoordInl_zeroIndex]; simpa using weightedCoeffTendstoZero_C (w := xWeight F) (1 : H)
  · rw [frameCoordInl_of_ne F h]; exact weightedCoeffTendstoZero_X _

lemma weightedCoeffTendstoZero_xWeight_map_frameLinearForms (j : Fin F.m ⊕ Fin F.M1) : WeightedCoeffTendstoZero (xWeight F) (MvPowerSeries.map τ (frameLinearForms F.M F.a j)) := by
  have hw := xWeight_nonneg F
  have hlin : ∀ l, WeightedCoeffTendstoZero (xWeight F) (MvPowerSeries.map τ (frameLinearForms F.M F.a (Sum.inl l))) := fun l => by
    rw [map_frameLinearForms_inl]
    exact (weightedNullSubring (H := H) hw).sum_mem fun l' _ => (weightedNullSubring (H := H) hw).mul_mem (weightedCoeffTendstoZero_C _) (weightedCoeffTendstoZero_xWeight_frameCoordInl l')
  rcases j with l | r
  · exact hlin l
  · rw [map_frameLinearForms_inr]
    exact (weightedNullSubring (H := H) hw).add_mem (weightedCoeffTendstoZero_X _) ((weightedNullSubring (H := H) hw).sum_mem fun l _ =>
      (weightedNullSubring (H := H) hw).mul_mem (weightedCoeffTendstoZero_C _) (hlin l))

lemma evalSubst_frameCoordInl_changedPoint (hBt : ∀ a l, a < l → B a l = 0) (hBd : ∀ a, B a a = τ (F.M a a)) (l : Fin F.m) :
    evalSubst (frameCoordInl l : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) (changedPoint F τ B) = changedLinearForms F τ B l := by
  by_cases h : l = zeroIndex F
  · rw [h, frameCoordInl_zeroIndex, changedLinearForms_zeroIndex hBt hBd]
    simpa using evalSubst_C (z := changedPoint F τ B) (σ := Fin F.m ⊕ Fin F.M1) (1 : H)
  · rw [frameCoordInl_of_ne F h, evalSubst_X]; rfl

lemma evalSubst_map_frameLinearForms_inl_changedPoint (hBt : ∀ a l, a < l → B a l = 0) (hBd : ∀ a, B a a = τ (F.M a a))
    (hQ : ∀ l l', ‖frameChangeMatrix F τ B l l'‖ ≤ 1) (l : Fin F.m) :
    evalSubst (MvPowerSeries.map τ (frameLinearForms F.M F.a (Sum.inl l))) (changedPoint F τ B) = invMatrixForms F B l := by
  have hw := xWeight_nonneg F
  have hz := coeffNormBounded_changedPoint hQ
  rw [map_frameLinearForms_inl, evalSubst_sum hw hz _ _ fun l' => weightedCoeffTendstoZero_mul hw (weightedCoeffTendstoZero_C _) (weightedCoeffTendstoZero_xWeight_frameCoordInl l'), ← sum_inv_matrix_mul_changedLinearForms]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [evalSubst_mul hw hz (weightedCoeffTendstoZero_C _) (weightedCoeffTendstoZero_xWeight_frameCoordInl l'), evalSubst_C, evalSubst_frameCoordInl_changedPoint hBt hBd]

lemma evalSubst_map_frameLinearForms_changedPoint (hBt : ∀ a l, a < l → B a l = 0) (hBd : ∀ a, B a a = τ (F.M a a))
    (hQ : ∀ l l', ‖frameChangeMatrix F τ B l l'‖ ≤ 1) (j : Fin F.m ⊕ Fin F.M1) :
    evalSubst (MvPowerSeries.map τ (frameLinearForms F.M F.a j)) (changedPoint F τ B) = setYZeroHom (frameLinearForms B (F.a.map τ) j) := by
  have hw := xWeight_nonneg F
  have hz := coeffNormBounded_changedPoint hQ
  rcases j with l | r
  · rw [evalSubst_map_frameLinearForms_inl_changedPoint hBt hBd hQ, setYZeroHom_frameLinearForms_inl]
  · have hin : ∀ l, WeightedCoeffTendstoZero (xWeight F) (C (τ (F.a r l)) * MvPowerSeries.map τ (frameLinearForms F.M F.a (Sum.inl l))) :=
      fun l => weightedCoeffTendstoZero_mul hw (weightedCoeffTendstoZero_C _) (weightedCoeffTendstoZero_xWeight_map_frameLinearForms _)
    rw [map_frameLinearForms_inr, evalSubst_add hz (weightedCoeffTendstoZero_X _) ((weightedNullSubring (H := H) hw).sum_mem fun l _ => hin l),
      evalSubst_X, evalSubst_sum hw hz _ _ hin]
    have e1 : ∀ l, evalSubst (C (τ (F.a r l)) * MvPowerSeries.map τ (frameLinearForms F.M F.a (Sum.inl l))) (changedPoint F τ B) =
        C (τ (F.a r l)) * invMatrixForms F B l := fun l => by
      rw [evalSubst_mul hw hz (weightedCoeffTendstoZero_C _) (weightedCoeffTendstoZero_xWeight_map_frameLinearForms _), evalSubst_C, evalSubst_map_frameLinearForms_inl_changedPoint hBt hBd hQ]
    rw [Finset.sum_congr rfl fun l _ => e1 l]
    have hr : setYZeroHom (frameLinearForms B (F.a.map τ) (Sum.inr r)) = ∑ l, C (τ (F.a r l)) * invMatrixForms F B l := by
      have e : frameLinearForms B (F.a.map τ) (Sum.inr r) =
          X (Sum.inr r) + ∑ l, C ((F.a.map τ) r l) * frameLinearForms B (F.a.map τ) (Sum.inl l) := rfl
      rw [e, map_add, setYZeroHom_X_inr, zero_add, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, setYZeroHom_C, setYZeroHom_frameLinearForms_inl, Matrix.map_apply]
    rw [hr]
    show (0 : MvPowerSeries (Fin F.m) H) + _ = _
    rw [zero_add]

end

section
variable {p : ℕ} {E κ H : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] [NormedField H]
  [IsUltrametricDist H] [CompleteSpace H] {F : FrobeniusFiniteFrame p E κ} {τ : E →+* H} {B : Matrix (Fin F.m) (Fin F.m) H}

lemma weightedCoeffTendstoZero_xWeight_map_approxHomTaylor (hτ : ∀ y, ‖τ y‖ = ‖y‖) (c : κ) : WeightedCoeffTendstoZero (xWeight F) (MvPowerSeries.map τ (F.alT c)) :=
  weightedCoeffTendstoZero_map F τ hτ (weightedCoeffTendstoZero_of_isWeightedRestricted F (F.alT_in 1 0 le_rfl le_rfl zero_lt_one (by rw [mul_one]; exact F.ρ_lt) c))

lemma weightedCoeffTendstoZero_xWeight_map_relationSeries (hτ : ∀ y, ‖τ y‖ = ‖y‖) (i : Fin F.nf) : WeightedCoeffTendstoZero (xWeight F) (MvPowerSeries.map τ (F.relationSeries i)) := by
  have hw := xWeight_nonneg F
  let S := weightedNullSubring (H := H) hw
  let alTs : κ →+* S := ((MvPowerSeries.map τ).comp F.alT).codRestrict S fun c => weightedCoeffTendstoZero_xWeight_map_approxHomTaylor hτ c
  let hXYs : Fin F.m ⊕ Fin F.M1 → S := fun j => ⟨MvPowerSeries.map τ (frameLinearForms F.M F.a j), weightedCoeffTendstoZero_xWeight_map_frameLinearForms j⟩
  have hFYe : MvPowerSeries.map τ (F.relationSeries i) =
      ((MvPolynomial.eval₂ alTs hXYs (F.f i) : S) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) := by
    unfold FrobeniusFiniteFrame.relationSeries
    rw [MvPolynomial.eval₂_comp_left (MvPowerSeries.map τ)]
    exact (MvPolynomial.eval₂_comp_left S.subtype alTs hXYs (F.f i)).symm
  rw [hFYe]; exact (MvPolynomial.eval₂ alTs hXYs (F.f i)).2

theorem evalSubst_map_relationSeries_changedPoint [hp : Fact p.Prime] [CharP H p] (hτ : ∀ y, ‖τ y‖ = ‖y‖)
    (hBt : ∀ a l, a < l → B a l = 0) (hBd : ∀ a, B a a = τ (F.M a a))
    (hQ : ∀ l l', ‖frameChangeMatrix F τ B l l'‖ ≤ 1) (al₂ : κ →+* MvPowerSeries (Fin F.m ⊕ Fin F.M1) H)
    (h_s0 : ∀ i, al₂ (F.s0 i) = C (τ (F.al (F.s0 i))))
    (h_ss : ∀ b, al₂ (F.ss b) = frameLinearForms B (F.a.map τ) (F.ssIdx b))
    (h_le : ∀ c I, ‖coeff I (al₂ c)‖ ≤ 1)
    (h_cl : ∃ r : ℝ, r < 1 ∧ ∀ c (J : Fin F.m →₀ ℕ), ‖coeff J (restrictYZero (al₂ c) - C (τ (F.al c)))‖ ≤ r)
    (i : Fin F.nf) : evalSubst (MvPowerSeries.map τ (F.relationSeries i)) (changedPoint F τ B) = frameRelationSeries F τ B al₂ i := by
  have hw := xWeight_nonneg F
  have hz := coeffNormBounded_changedPoint hQ
  have halN := weightedCoeffTendstoZero_xWeight_map_approxHomTaylor (F := F) hτ
  let S := weightedNullSubring (H := H) hw
  let alTs : κ →+* S := ((MvPowerSeries.map τ).comp F.alT).codRestrict S fun c => halN c
  let Φ : κ →+* MvPowerSeries (Fin F.m) H := (evalRingHom hw hz).comp alTs
  let Ψ : κ →+* MvPowerSeries (Fin F.m) H := setYZeroHom.comp al₂
  have hΦ : ∀ c, Φ c = evalSubst (MvPowerSeries.map τ (F.alT c)) (changedPoint F τ B) := fun c => rfl
  have hΨ : ∀ c, Ψ c = setYZeroHom (al₂ c) := fun c => rfl
  obtain ⟨r1, hr1, hr1'⟩ := F.alT_cong 1 0 le_rfl le_rfl zero_lt_one (by rw [mul_one]; exact F.ρ_lt)
  obtain ⟨r, hr, hr'⟩ := h_cl
  have hr10 : 0 ≤ r1 := le_trans (by positivity) (hr1' 0 0)
  have hΦΨ : Φ = Ψ := by
    refine ringHom_eq_of_isPBasis_of_coeffNormBounded_sub hp.out F.pbst Φ Ψ ?_ ?_ (r0 := max r1 r) (max_lt hr1 hr) ?_
    · rintro (i | b)
      · rw [hΦ, hΨ, Sum.elim_inl, F.alT_s0, MvPowerSeries.map_C, evalSubst_C, h_s0, setYZeroHom_C]
      · rw [hΦ, hΨ, Sum.elim_inr, F.alT_ss, evalSubst_map_frameLinearForms_changedPoint hBt hBd hQ, h_ss]
    · intro c J
      rw [hΨ, coeff_setYZeroHom]; exact h_le c _
    · intro c
      have e1 : evalSubst (MvPowerSeries.map τ (F.alT c - C (F.al c))) (changedPoint F τ B) =
          evalSubst (MvPowerSeries.map τ (F.alT c)) (changedPoint F τ B) - C (τ (F.al c)) := by
        rw [map_sub (MvPowerSeries.map τ), MvPowerSeries.map_C, evalSubst_sub hw hz (halN c) (weightedCoeffTendstoZero_C _), evalSubst_C]
      have hsplit : Φ c - Ψ c = evalSubst (MvPowerSeries.map τ (F.alT c - C (F.al c))) (changedPoint F τ B) +
          (C (τ (F.al c)) - setYZeroHom (al₂ c)) := by
        rw [hΦ, hΨ, e1]; ring
      rw [hsplit]
      refine coeffNormBounded_add ?_ ?_
      · refine coeffNormBounded_evalSubst hz (le_max_of_le_left hr10) fun I => ?_
        rw [coeff_map, hτ, show xWeight F = Sum.elim (fun _ : Fin F.m => (1 : ℝ)) (fun _ : Fin F.M1 => 0) from rfl,
          monomialWeight_sumElim, ← mul_assoc]
        exact (hr1' c I).trans (le_max_left _ _)
      · intro J
        have h1 := hr' c J
        rw [restrictYZero_eq_setYZeroHom] at h1
        rw [← norm_neg, ← map_neg, neg_sub]
        exact h1.trans (le_max_right _ _)
  let hXYs : Fin F.m ⊕ Fin F.M1 → S := fun j => ⟨MvPowerSeries.map τ (frameLinearForms F.M F.a j), weightedCoeffTendstoZero_xWeight_map_frameLinearForms j⟩
  have hFYe : MvPowerSeries.map τ (F.relationSeries i) =
      ((MvPolynomial.eval₂ alTs hXYs (F.f i) : S) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) := by
    unfold FrobeniusFiniteFrame.relationSeries
    rw [MvPolynomial.eval₂_comp_left (MvPowerSeries.map τ)]
    exact (MvPolynomial.eval₂_comp_left S.subtype alTs hXYs (F.f i)).symm
  rw [hFYe, ← evalRingHom_apply hw hz, MvPolynomial.eval₂_comp_left (evalRingHom hw hz)]
  have e3 : (evalRingHom hw hz) ∘ hXYs = setYZeroHom ∘ frameLinearForms B (F.a.map τ) := by
    funext j; exact evalSubst_map_frameLinearForms_changedPoint hBt hBd hQ j
  have e2 : (evalRingHom hw hz).comp alTs = setYZeroHom.comp al₂ := hΦΨ
  rw [e2, e3, ← MvPolynomial.eval₂_comp_left]
  unfold frameRelationSeries; rw [restrictYZero_eq_setYZeroHom]

end

section
variable {p : ℕ} {E κ H : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] [NormedField H]
  [IsUltrametricDist H] [CompleteSpace H] {F : FrobeniusFiniteFrame p E κ} {τ : E →+* H} {B : Matrix (Fin F.m) (Fin F.m) H}

lemma monomialWeight_one (I : Fin F.m →₀ ℕ) : monomialWeight (fun _ : Fin F.m => (1 : ℝ)) I = 1 := by
  simp [monomialWeight, Finsupp.prod]

lemma weightedCoeffTendstoZero_one_of_isRestricted {A : MvPowerSeries (Fin F.m) H} (h : Desingularization.NonarchimedeanAnalysis.IsRestricted A) : WeightedCoeffTendstoZero (fun _ : Fin F.m => (1 : ℝ)) A :=
  fun δ hδ => (h δ hδ).subset fun I hI => by simpa [monomialWeight_one] using hI

lemma isRestricted_of_weightedCoeffTendstoZero_one {A : MvPowerSeries (Fin F.m) H} (h : WeightedCoeffTendstoZero (fun _ : Fin F.m => (1 : ℝ)) A) : Desingularization.NonarchimedeanAnalysis.IsRestricted A :=
  fun δ hδ => (h δ hδ).subset fun I hI => by simpa [monomialWeight_one] using hI

lemma isRestricted_setYZeroHom {A : MvPowerSeries (Fin F.m ⊕ Fin F.M1) H} (h : WeightedCoeffTendstoZero (xWeight F) A) : Desingularization.NonarchimedeanAnalysis.IsRestricted (setYZeroHom A) := by
  intro δ hδ
  refine ((h δ hδ).preimage (Finsupp.mapDomain_injective Sum.inl_injective).injOn).subset ?_
  intro J hJ
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, coeff_setYZeroHom] at hJ ⊢
  have hw : monomialWeight (xWeight F) (Finsupp.mapDomain Sum.inl J) = 1 := by
    unfold monomialWeight
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [xWeight, Finsupp.prod]
  rw [hw, mul_one]; exact hJ

lemma isRestricted_coe (g : MvPolynomial (Fin F.m) H) : Desingularization.NonarchimedeanAnalysis.IsRestricted (g : MvPowerSeries (Fin F.m) H) := by
  intro δ hδ
  refine (g.support.finite_toSet).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, MvPolynomial.coeff_coe] at hI
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h0; rw [h0, norm_zero] at hI; linarith

lemma bddAbove_norm_coeff_of_isRestricted {A : MvPowerSeries (Fin F.m) H} (h : Desingularization.NonarchimedeanAnalysis.IsRestricted A) :
    BddAbove (Set.range fun I => ‖coeff I A‖) := by
  have hfin := h 1 one_pos
  refine ⟨max 1 (∑ I ∈ hfin.toFinset, ‖coeff I A‖), ?_⟩
  rintro _ ⟨I, rfl⟩
  by_cases hI : 1 ≤ ‖coeff I A‖
  · exact le_max_of_le_right (Finset.single_le_sum (f := fun I => ‖coeff I A‖) (fun _ _ => norm_nonneg _)
      (hfin.mem_toFinset.2 hI))
  · exact le_max_of_le_left (le_of_lt (not_le.mp hI))

lemma supNorm_nonneg (A : MvPowerSeries (Fin F.m) H) : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm A := Real.iSup_nonneg fun _ => norm_nonneg _

noncomputable def changedLinearFormsPoly (F : FrobeniusFiniteFrame p E κ) (τ : E →+* H) (B : Matrix (Fin F.m) (Fin F.m) H) :
    Fin F.m → MvPolynomial (Fin F.m) H :=
  fun l => ∑ l', MvPolynomial.C (frameChangeMatrix F τ B l l') * (if (l' : ℕ) = 0 then 1 else MvPolynomial.X l')

lemma coe_changedLinearFormsPoly (l : Fin F.m) :
    ((changedLinearFormsPoly F τ B l : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) = changedLinearForms F τ B l := by
  unfold changedLinearFormsPoly changedLinearForms frameCoord
  rw [show ((∑ l', MvPolynomial.C (frameChangeMatrix F τ B l l') * (if (l' : ℕ) = 0 then 1 else MvPolynomial.X l') :
      MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) = MvPolynomial.coeToMvPowerSeries.ringHom
      (∑ l', MvPolynomial.C (frameChangeMatrix F τ B l l') * (if (l' : ℕ) = 0 then 1 else MvPolynomial.X l')) from rfl, map_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [map_mul, apply_ite MvPolynomial.coeToMvPowerSeries.ringHom, map_one]
  simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]

lemma evalSubst_coe_changedLinearForms (hQ : ∀ l l', ‖frameChangeMatrix F τ B l l'‖ ≤ 1) (g : MvPolynomial (Fin F.m) H) :
    evalSubst (g : MvPowerSeries (Fin F.m) H) (changedLinearForms F τ B) = ((MvPolynomial.aeval (changedLinearFormsPoly F τ B) g :
      MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) := by
  have hw1 : ∀ l : Fin F.m, 0 ≤ (fun _ : Fin F.m => (1 : ℝ)) l := fun _ => zero_le_one
  have hz1 : ∀ l, CoeffNormBounded (changedLinearForms F τ B l) ((fun _ : Fin F.m => (1 : ℝ)) l) := fun l => coeffNormBounded_sum_C_mul_frameCoord F zero_le_one (hQ l)
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.coe_C, evalSubst_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coe_C]
  | add p q hp hq =>
    rw [MvPolynomial.coe_add, evalSubst_add hz1 (weightedCoeffTendstoZero_one_of_isRestricted (isRestricted_coe p)) (weightedCoeffTendstoZero_one_of_isRestricted (isRestricted_coe q)), hp, hq,
      map_add, MvPolynomial.coe_add]
  | mul_X p n hp =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, evalSubst_mul hw1 hz1 (weightedCoeffTendstoZero_one_of_isRestricted (isRestricted_coe p)) (weightedCoeffTendstoZero_X _), hp,
      evalSubst_X, map_mul, MvPolynomial.aeval_X, MvPolynomial.coe_mul, coe_changedLinearFormsPoly]

lemma exists_aeval_changedLinearFormsPoly_eq_linearSubst_add (g : MvPolynomial (Fin F.m) H) : ∃ c : MvPolynomial (Fin F.m) H,
    MvPolynomial.aeval (changedLinearFormsPoly F τ B) g = linearSubst (frameChangeMatrix F τ B) g + c * (MvPolynomial.X (zeroIndex F) - 1) := by
  set I : Ideal (MvPolynomial (Fin F.m) H) := Ideal.span {MvPolynomial.X (zeroIndex F) - 1} with hI
  have hmem : ∀ l, changedLinearFormsPoly F τ B l - ∑ l', MvPolynomial.C (frameChangeMatrix F τ B l l') * MvPolynomial.X l' ∈ I := by
    intro l
    unfold changedLinearFormsPoly
    rw [← Finset.sum_sub_distrib]
    refine I.sum_mem fun l' _ => ?_
    rw [← mul_sub]
    refine I.mul_mem_left _ ?_
    split_ifs with h
    · have hl' : l' = zeroIndex F := Fin.ext h
      rw [hl', show (1 : MvPolynomial (Fin F.m) H) - MvPolynomial.X (zeroIndex F) = -(MvPolynomial.X (zeroIndex F) - 1) by ring]
      exact I.neg_mem (Ideal.subset_span rfl)
    · rw [sub_self]; exact I.zero_mem
  have hq : Ideal.Quotient.mkₐ H I (MvPolynomial.aeval (changedLinearFormsPoly F τ B) g) =
      Ideal.Quotient.mkₐ H I (linearSubst (frameChangeMatrix F τ B) g) := by
    have hf : (fun l => Ideal.Quotient.mkₐ H I (changedLinearFormsPoly F τ B l)) =
        (fun l => Ideal.Quotient.mkₐ H I (∑ l', MvPolynomial.C (frameChangeMatrix F τ B l l') * MvPolynomial.X l')) :=
      funext fun l => by rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq.2 (hmem l)
    unfold linearSubst
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf, ← MvPolynomial.comp_aeval, AlgHom.comp_apply]
  rw [Ideal.Quotient.mkₐ_eq_mk] at hq
  have hd : MvPolynomial.aeval (changedLinearFormsPoly F τ B) g - linearSubst (frameChangeMatrix F τ B) g ∈ I := Ideal.Quotient.eq.1 hq
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hd
  exact ⟨c, by rw [hc]; ring⟩

end

section
variable {p : ℕ} {E κ H : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] [NormedField H]
  [IsUltrametricDist H] [CompleteSpace H]

lemma supNorm_evalSubst_changedLinearForms_le {F : FrobeniusFiniteFrame p E κ} {τ : E →+* H} {B : Matrix (Fin F.m) (Fin F.m) H}
    (hQ : ∀ l l', ‖frameChangeMatrix F τ B l l'‖ ≤ 1) {A : MvPowerSeries (Fin F.m) H} (hA : Desingularization.NonarchimedeanAnalysis.IsRestricted A) :
    Desingularization.NonarchimedeanAnalysis.supNorm (evalSubst A (changedLinearForms F τ B)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm A := by
  have hz1 : ∀ l, CoeffNormBounded (changedLinearForms F τ B l) ((fun _ : Fin F.m => (1 : ℝ)) l) := fun l => coeffNormBounded_sum_C_mul_frameCoord F zero_le_one (hQ l)
  have hb := coeffNormBounded_evalSubst hz1 (supNorm_nonneg A) fun I => by
    rw [monomialWeight_one, mul_one]; exact le_ciSup (bddAbove_norm_coeff_of_isRestricted hA) I
  exact Real.iSup_le (fun J => hb J) (supNorm_nonneg A)

theorem evalSubst_map_relationsAtZero_changedLinearForms [Fact p.Prime] [CharP H p] {F : FrobeniusFiniteFrame p E κ} {τ : E →+* H} (hτ : ∀ y, ‖τ y‖ = ‖y‖)
    {B : Matrix (Fin F.m) (Fin F.m) H} (hBt : ∀ a l, a < l → B a l = 0) (hBd : ∀ a, B a a = τ (F.M a a))
    (hQ : ∀ l l', ‖frameChangeMatrix F τ B l l'‖ ≤ 1) (al₂ : κ →+* MvPowerSeries (Fin F.m ⊕ Fin F.M1) H)
    (h_s0 : ∀ i, al₂ (F.s0 i) = C (τ (F.al (F.s0 i))))
    (h_ss : ∀ b, al₂ (F.ss b) = frameLinearForms B (F.a.map τ) (F.ssIdx b))
    (h_le : ∀ c I, ‖coeff I (al₂ c)‖ ≤ 1)
    (h_cl : ∃ r : ℝ, r < 1 ∧ ∀ c (J : Fin F.m →₀ ℕ), ‖coeff J (restrictYZero (al₂ c) - C (τ (F.al c)))‖ ≤ r)
    (i : Fin F.nf) : evalSubst (MvPowerSeries.map τ (F.relationsAtZero i)) (changedLinearForms F τ B) = frameRelationSeries F τ B al₂ i := by
  have e : MvPowerSeries.map τ (F.relationsAtZero i) = setYZeroHom (MvPowerSeries.map τ (F.relationSeries i)) := by
    unfold FrobeniusFiniteFrame.relationsAtZero; rw [map_restrictYZero, restrictYZero_eq_setYZeroHom]
  rw [e, ← evalSubst_sumElim_zero]
  exact evalSubst_map_relationSeries_changedPoint hτ hBt hBd hQ al₂ h_s0 h_ss h_le h_cl i

theorem residueNorm_linearSubst_le [Fact p.Prime] [CharP E p] [CharP H p] (F : FrobeniusFiniteFrame p E κ) (τ : E →+* H)
    (hτ : ∀ y, ‖τ y‖ = ‖y‖) (B : Matrix (Fin F.m) (Fin F.m) H) (hBt : ∀ a l, a < l → B a l = 0)
    (hBd : ∀ a, B a a = τ (F.M a a)) (hQ : ∀ l l', ‖((F.M.map τ) * B⁻¹) l l'‖ ≤ 1)
    (al₂ : κ →+* MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) (h_s0 : ∀ i, al₂ (F.s0 i) = C (τ (F.al (F.s0 i))))
    (h_ss : ∀ b, al₂ (F.ss b) = frameLinearForms B (F.a.map τ) (F.ssIdx b)) (h_le : ∀ c I, ‖coeff I (al₂ c)‖ ≤ 1)
    (h_cl : ∃ r : ℝ, r < 1 ∧ ∀ c (J : Fin F.m →₀ ℕ), ‖coeff J (restrictYZero (al₂ c) - C (τ (F.al c)))‖ ≤ r)
    (g : MvPolynomial (Fin F.m) H) :
    residueNorm F τ B al₂ ((linearSubst ((F.M.map τ) * B⁻¹) g : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) ≤
      F.residueNormModXZeroSubOne τ (g : MvPowerSeries (Fin F.m) H) := by
  have hQ' : ∀ l l', ‖frameChangeMatrix F τ B l l'‖ ≤ 1 := hQ
  have hw1 : ∀ l : Fin F.m, 0 ≤ (fun _ : Fin F.m => (1 : ℝ)) l := fun _ => zero_le_one
  have hz1 : ∀ l, CoeffNormBounded (changedLinearForms F τ B l) ((fun _ : Fin F.m => (1 : ℝ)) l) := fun l => coeffNormBounded_sum_C_mul_frameCoord F zero_le_one (hQ l)
  have hzd : ∀ l, TotalDegreeLE (changedLinearForms F τ B l) 1 := fun l => totalDegreeLE_sum_C_mul_frameCoord F _
  have hres0 : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries (Fin F.m) H) := by
    simpa using isRestricted_coe (F := F) (0 : MvPolynomial (Fin F.m) H)
  have hF0r : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.map τ (F.relationsAtZero i)) := fun i => by
    have e : MvPowerSeries.map τ (F.relationsAtZero i) = setYZeroHom (MvPowerSeries.map τ (F.relationSeries i)) := by
      unfold FrobeniusFiniteFrame.relationsAtZero; rw [map_restrictYZero, restrictYZero_eq_setYZeroHom]
    rw [e]; exact isRestricted_setYZeroHom (weightedCoeffTendstoZero_xWeight_map_relationSeries hτ i)
  obtain ⟨c, hc⟩ := exists_aeval_changedLinearFormsPoly_eq_linearSubst_add (F := F) (τ := τ) (B := B) g
  have : Nonempty {q : (Fin F.nf → MvPowerSeries (Fin F.m) H) × MvPowerSeries (Fin F.m) H //
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2} := ⟨⟨(0, 0), fun _ => hres0, hres0⟩⟩
  unfold FrobeniusFiniteFrame.residueNormModXZeroSubOne
  refine le_ciInf fun q => ?_
  obtain ⟨⟨qs, q0⟩, hqs, hq0⟩ := q
  dsimp only
  have nX : WeightedCoeffTendstoZero (fun _ : Fin F.m => (1 : ℝ)) (X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) H) :=
    (weightedNullSubring (H := H) hw1).sub_mem (weightedCoeffTendstoZero_X _) (weightedNullSubring (H := H) hw1).one_mem
  have n1 : ∀ i, WeightedCoeffTendstoZero (fun _ : Fin F.m => (1 : ℝ)) (qs i * MvPowerSeries.map τ (F.relationsAtZero i)) := fun i =>
    weightedCoeffTendstoZero_mul hw1 (weightedCoeffTendstoZero_one_of_isRestricted (hqs i)) (weightedCoeffTendstoZero_one_of_isRestricted (hF0r i))
  have nG : WeightedCoeffTendstoZero (fun _ : Fin F.m => (1 : ℝ)) (g : MvPowerSeries (Fin F.m) H) := weightedCoeffTendstoZero_one_of_isRestricted (isRestricted_coe g)
  have nSum : WeightedCoeffTendstoZero (fun _ : Fin F.m => (1 : ℝ)) (∑ i, qs i * MvPowerSeries.map τ (F.relationsAtZero i)) :=
    (weightedNullSubring (H := H) hw1).sum_mem fun i _ => n1 i
  have nQ0 : WeightedCoeffTendstoZero (fun _ : Fin F.m => (1 : ℝ)) (q0 * (X ⟨0, F.m_pos⟩ - 1)) := weightedCoeffTendstoZero_mul hw1 (weightedCoeffTendstoZero_one_of_isRestricted hq0) nX
  have nS : WeightedCoeffTendstoZero (fun _ : Fin F.m => (1 : ℝ)) ((g : MvPowerSeries (Fin F.m) H) +
      ∑ i, qs i * MvPowerSeries.map τ (F.relationsAtZero i) + q0 * (X ⟨0, F.m_pos⟩ - 1)) :=
    (weightedNullSubring (H := H) hw1).add_mem ((weightedNullSubring (H := H) hw1).add_mem nG nSum) nQ0
  have e_g : evalSubst (g : MvPowerSeries (Fin F.m) H) (changedLinearForms F τ B) =
      ((linearSubst ((F.M.map τ) * B⁻¹) g : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) +
        (c : MvPowerSeries (Fin F.m) H) * (X ⟨0, F.m_pos⟩ - 1) := by
    rw [evalSubst_coe_changedLinearForms hQ' g, hc]
    show MvPolynomial.coeToMvPowerSeries.ringHom (linearSubst (frameChangeMatrix F τ B) g + c * (MvPolynomial.X (zeroIndex F) - 1)) = _
    rw [map_add, map_mul, map_sub, map_one]
    simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
    rfl
  have e_sum : evalSubst (∑ i, qs i * MvPowerSeries.map τ (F.relationsAtZero i)) (changedLinearForms F τ B) =
      ∑ i, evalSubst (qs i) (changedLinearForms F τ B) * frameRelationSeries F τ B al₂ i := by
    rw [evalSubst_sum hw1 hz1 _ _ n1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalSubst_mul hw1 hz1 (weightedCoeffTendstoZero_one_of_isRestricted (hqs i)) (weightedCoeffTendstoZero_one_of_isRestricted (hF0r i)),
      evalSubst_map_relationsAtZero_changedLinearForms hτ hBt hBd hQ' al₂ h_s0 h_ss h_le h_cl i]
  have e_one : evalSubst (1 : MvPowerSeries (Fin F.m) H) (changedLinearForms F τ B) = 1 := by
    simpa using evalSubst_C (z := changedLinearForms F τ B) (σ := Fin F.m) (1 : H)
  have e_q0 : evalSubst (q0 * (X ⟨0, F.m_pos⟩ - 1)) (changedLinearForms F τ B) = 0 := by
    have h0 : changedLinearForms F τ B ⟨0, F.m_pos⟩ = 1 := changedLinearForms_zeroIndex hBt hBd
    rw [evalSubst_mul hw1 hz1 (weightedCoeffTendstoZero_one_of_isRestricted hq0) nX,
      evalSubst_sub hw1 hz1 (weightedCoeffTendstoZero_X _) (weightedNullSubring (H := H) hw1).one_mem, evalSubst_X, e_one, h0, sub_self, mul_zero]
  have hev : evalSubst ((g : MvPowerSeries (Fin F.m) H) + ∑ i, qs i * MvPowerSeries.map τ (F.relationsAtZero i) +
      q0 * (X ⟨0, F.m_pos⟩ - 1)) (changedLinearForms F τ B) =
      ((linearSubst ((F.M.map τ) * B⁻¹) g : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) +
        ∑ i, evalSubst (qs i) (changedLinearForms F τ B) * frameRelationSeries F τ B al₂ i + (c : MvPowerSeries (Fin F.m) H) * (X ⟨0, F.m_pos⟩ - 1) := by
    rw [evalSubst_add hz1 ((weightedNullSubring (H := H) hw1).add_mem nG nSum) nQ0, evalSubst_add hz1 nG nSum, e_g, e_sum, e_q0]
    ring
  have h1 : residueNorm F τ B al₂ ((linearSubst ((F.M.map τ) * B⁻¹) g : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) ≤
      Desingularization.NonarchimedeanAnalysis.supNorm (evalSubst ((g : MvPowerSeries (Fin F.m) H) + ∑ i, qs i * MvPowerSeries.map τ (F.relationsAtZero i) +
        q0 * (X ⟨0, F.m_pos⟩ - 1)) (changedLinearForms F τ B)) := by
    rw [hev]
    have hr1 : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (evalSubst (qs i) (changedLinearForms F τ B)) := fun i => isRestricted_evalSubst hz1 hzd (weightedCoeffTendstoZero_one_of_isRestricted (hqs i))
    have hr2 : Desingularization.NonarchimedeanAnalysis.IsRestricted (c : MvPowerSeries (Fin F.m) H) := isRestricted_coe c
    let qq : {q : (Fin F.nf → MvPowerSeries (Fin F.m) H) × MvPowerSeries (Fin F.m) H //
        (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2} :=
      ⟨(fun i => evalSubst (qs i) (changedLinearForms F τ B), (c : MvPowerSeries (Fin F.m) H)), hr1, hr2⟩
    have hbdd : BddBelow (Set.range fun q : {q : (Fin F.nf → MvPowerSeries (Fin F.m) H) × MvPowerSeries (Fin F.m) H //
        (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2} =>
        Desingularization.NonarchimedeanAnalysis.supNorm (((linearSubst ((F.M.map τ) * B⁻¹) g : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) +
          ∑ i, q.1.1 i * frameRelationSeries F τ B al₂ i + q.1.2 * (X ⟨0, F.m_pos⟩ - 1))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x, rfl⟩; exact supNorm_nonneg _
    exact ciInf_le hbdd qq
  exact h1.trans (supNorm_evalSubst_changedLinearForms_le hQ' (isRestricted_of_weightedCoeffTendstoZero_one nS))

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.AmbientFrame
