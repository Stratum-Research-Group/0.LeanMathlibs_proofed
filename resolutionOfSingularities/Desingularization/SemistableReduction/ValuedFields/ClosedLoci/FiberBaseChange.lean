import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberCases
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {σ : Type} [Fintype σ] [DecidableEq σ]
  {B : IntermediateField k L} {y : σ → L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries σ P}

lemma linearPart_map {Q : Type u} [NormedField Q] (i : P →+* Q) (F : σ → MvPowerSeries σ P) :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun a => map i (F a)) = i (Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart F) := by
  unfold Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart
  rw [RingHom.map_det]
  congr 1

theorem fiber_baseChange (hf : IsFibration B y η Ψ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q]
    [Algebra k Q] (i : P →ₐ[k] Q) (hi : Desingularization.SemistableReduction.RegularModels.HullDynamics.iso i) :
    ∃ Ψ' : L →ₐ[k] MvPowerSeries σ Q, (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) ∧
      IsFibration B y (i.comp η) Ψ' := by
  refine ⟨(mapField i).comp Ψ, fun h => rfl, ⟨⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩, ?_, ?_⟩⟩
  · rw [AlgHom.comp_apply, mapFractionField_apply, constantCoeff_map, hf.ctr.const]; rfl
  · rw [AlgHom.comp_apply, mapFractionField_apply, coeff_map, AlgHom.comp_apply]
    show ‖i _‖ ≤ ‖i _‖
    rw [hi, hi]; exact hf.ctr.contr h I
  · rw [AlgHom.comp_apply, mapFractionField_apply, hf.ctr.cst b hb, map_C]; rfl
  · show Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun a => map (i : P →+* Q) (Ψ (y a))) ≠ 0
    rw [linearPart_map]
    exact (map_ne_zero_iff _ (i : P →+* Q).injective).2 hf.et
  · intro Q' _ _ _ i' hi' σ' _ Ψ'' hctr
    obtain ⟨τ, hτ, hτe⟩ := hf.univ Q' (i'.comp i) (fun x => by
      rw [AlgHom.comp_apply, hi', hi]) σ' Ψ'' hctr
    refine ⟨τ, hτ, fun h => ?_⟩
    rw [hτe h, AlgHom.comp_apply, mapFractionField_apply]
    congr 1

theorem fiber_independent (hf : IsFibration B y η Ψ) {y' : σ → L} (hrel' : IsRelativelySeparating B y') : IsFibration B y' η Ψ := by
  refine ⟨hf.ctr, ?_, hf.univ⟩
  intro h0
  unfold Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart at h0
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hsep : ∀ g : L, IsSeparable (IntermediateField.adjoin k ((B : Set L) ∪ Set.range y')) g :=
    fun g => isSeparable_restrict B _ g (hrel'.2 g)
  have hz : ∀ x, linearPart Ψ c x = 0 := by
    refine derivation_eq_zero _ hsep η (linearPart Ψ c) (linearDerivation_mul Ψ η hf.ctr.const c) fun x hx => ?_
    rcases hx with hb | ⟨a, rfl⟩
    · exact linearDerivation_C Ψ c (hf.ctr.cst x hb)
    · have := congrFun hMc a
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [linearDerivation_apply, ← this]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  apply hf.et
  unfold Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc0, funext fun a => ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  rw [← hz (y a), linearDerivation_apply]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem fiber_volume (hf : IsFibration B y η Ψ) (Ψ' : L →ₐ[k] MvPowerSeries σ P) (hc : IsContraction B η Ψ') :
    ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Ψ' (y a)‖ ≤ ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Ψ (y a)‖ ∧
      (‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Ψ (y a)‖ ≤ ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Ψ' (y a)‖ → IsFibration B y η Ψ') := by
  obtain ⟨τ, hτ, hτe⟩ := hf.univ P (AlgHom.id k P) (fun x => rfl) σ Ψ' (by rwa [AlgHom.id_comp])
  have hτe' : ∀ h, Ψ' h = subst τ (Ψ h) := fun h => by
    rw [hτe h]; congr 1
  have hτ1 : ∀ c, order 1 (τ c) := fun c => order_eq_one_iff.2 (hτ c).2
  have hlin : Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun a => Ψ' (y a)) = Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun a => Ψ (y a)) * Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart τ := by
    simp only [hτe']; exact linearPart_subst _ τ hτ1
  have hτn : ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart τ‖ ≤ 1 := norm_det_le_one _ (fun i j => (hτ i).1 _)
  have hpos : 0 < ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Ψ (y a)‖ := norm_pos_iff.2 hf.et
  refine ⟨?_, fun hge => ?_⟩
  · rw [hlin, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hτn
  have hτ1n : ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart τ‖ = 1 := by
    refine le_antisymm hτn ?_
    rw [hlin, norm_mul] at hge
    exact (le_mul_iff_one_le_right hpos).1 hge
  refine ⟨hc, ?_, ?_⟩
  · rw [hlin]
    exact mul_ne_zero hf.et (fun h0 => by rw [h0, norm_zero] at hτ1n; exact zero_ne_one hτ1n)
  intro Q _ _ _ i hi σ' _ Ψ'' hctr
  obtain ⟨ρ, hρ, hρe⟩ := hf.univ Q i hi σ' Ψ'' hctr
  have hρ1 : ∀ c, order 1 (ρ c) := fun c => order_eq_one_iff.2 (hρ c).2
  set E : σ → MvPowerSeries σ Q := fun c => map (i : P →+* Q) (τ c) with hEdef
  have hE0 : ∀ c, constantCoeff (E c) = 0 := fun c => by
    simp [hEdef, constantCoeff_map, (hτ c).2]
  set A : Matrix σ σ Q := Matrix.of fun c l => coeff (Finsupp.single l 1) (E c) with hAdef
  have hE1 : ∀ c l, coeff (Finsupp.single l 1) (E c) = A c l := fun _ _ => rfl
  have hdetA : ‖A.det‖ = 1 := by
    have : A.det = Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart E := rfl
    rw [this, hEdef, linearPart_map, show ((i : P →+* Q) (Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart τ)) = i (Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart τ) from rfl, hi,
      hτ1n]
  have hEint : ∀ c, IntegralityCondition (E c) := fun c I => by
    rw [hEdef]; simp only [coeff_map]
    show ‖i _‖ ≤ 1
    rw [hi]; exact (hτ c).1 I
  have hAint : ∀ c l, ‖A c l‖ ≤ 1 := fun c l => hEint c _
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 (fun h0 => by
    rw [h0, norm_zero] at hdetA; exact zero_ne_one hdetA))
  obtain ⟨hG1, -, hGr⟩ := subst_substInverse hE0 hE1 hAB
  have hGint := hasIntegralCoeffs_substInverse hE0 hE1 hEint (norm_inv_le_one A hAint hdetA)
  have hE1' : ∀ c, order 1 (E c) := fun c => order_eq_one_iff.2 (hE0 c)
  refine ⟨fun c => subst ρ (inverse E A A⁻¹ c), fun c => ⟨hasIntegralCoeffs_subst hρ1 (fun d => (hρ d).1)
    (hGint c), order_eq_one_iff.1 (order_subst hρ1 _ (hG1 c))⟩, fun h => ?_⟩
  have hρ'1 : ∀ c, order 1 (subst ρ (inverse E A A⁻¹ c)) := fun c => order_subst hρ1 _ (hG1 c)
  have hsub : ∀ c, subst (fun d => subst ρ (inverse E A A⁻¹ d)) (E c) = ρ c := fun c => by
    rw [← subst_comp_subst_apply (hasSubst_of_order_pos hG1) (hasSubst_of_order_pos hρ1), hGr,
      subst_X (hasSubst_of_order_pos hρ1)]
  rw [hρe h, hτe' h, map_subst (hasSubst_of_order_pos hτ1),
    subst_comp_subst_apply (hasSubst_of_order_pos hE1') (hasSubst_of_order_pos hρ'1)]
  congr 1
  funext c
  exact (hsub c).symm

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange
