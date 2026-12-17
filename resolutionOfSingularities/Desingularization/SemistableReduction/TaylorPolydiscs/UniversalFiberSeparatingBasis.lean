import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalFiberRestriction
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {σ : Type} [Fintype σ] [DecidableEq σ]
  {B : IntermediateField k L} {y : σ → L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries σ P}

lemma jacobianAtOrigin_map {Q : Type u} [NormedField Q] (i : P →+* Q) (F : σ → MvPowerSeries σ P) :
    Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun a => map i (F a)) = i (Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin F) := by
  unfold Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin
  rw [RingHom.map_det]
  congr 1

theorem exists_map_isUniversalPolydiscFiber (hf : IsUniversalPolydiscFiber B y η Ψ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q]
    [Algebra k Q] (i : P →ₐ[k] Q) (hi : Desingularization.SemistableReduction.UniversalPolydiscs.IsIsometric i) :
    ∃ Ψ' : L →ₐ[k] MvPowerSeries σ Q, (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) ∧
      IsUniversalPolydiscFiber B y (i.comp η) Ψ' := by
  refine ⟨(mapAlgHom i).comp Ψ, fun h => rfl, ⟨⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩, ?_, ?_⟩⟩
  · rw [AlgHom.comp_apply, mapAlgHom_apply, constantCoeff_map, hf.ctr.const]; rfl
  · rw [AlgHom.comp_apply, mapAlgHom_apply, coeff_map, AlgHom.comp_apply]
    show ‖i _‖ ≤ ‖i _‖
    rw [hi, hi]; exact hf.ctr.contr h I
  · rw [AlgHom.comp_apply, mapAlgHom_apply, hf.ctr.cst b hb, map_C]; rfl
  · show Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun a => map (i : P →+* Q) (Ψ (y a))) ≠ 0
    rw [jacobianAtOrigin_map]
    exact (map_ne_zero_iff _ (i : P →+* Q).injective).2 hf.et
  · intro Q' _ _ _ i' hi' σ' _ Ψ'' hctr
    obtain ⟨τ, hτ, hτe⟩ := hf.univ Q' (i'.comp i) (fun x => by
      rw [AlgHom.comp_apply, hi', hi]) σ' Ψ'' hctr
    refine ⟨τ, hτ, fun h => ?_⟩
    rw [hτe h, AlgHom.comp_apply, mapAlgHom_apply]
    congr 1

theorem isUniversalPolydiscFiber_of_isSeparatingTranscendenceBasisOver (hf : IsUniversalPolydiscFiber B y η Ψ) {y' : σ → L} (hrel' : IsSeparatingTranscendenceBasisOver B y') : IsUniversalPolydiscFiber B y' η Ψ := by
  refine ⟨hf.ctr, ?_, hf.univ⟩
  intro h0
  unfold Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin at h0
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hsep : ∀ g : L, IsSeparable (IntermediateField.adjoin k ((B : Set L) ∪ Set.range y')) g :=
    fun g => isSeparable_adjoin_union_of_isSeparable_adjoin B _ g (hrel'.2 g)
  have hz : ∀ x, tangentDerivation Ψ c x = 0 := by
    refine derivation_eq_zero_of_isSeparable _ hsep η (tangentDerivation Ψ c) (tangentDerivation_mul Ψ η hf.ctr.const c) fun x hx => ?_
    rcases hx with hb | ⟨a, rfl⟩
    · exact tangentDerivation_eq_zero_of_eq_C Ψ c (hf.ctr.cst x hb)
    · have := congrFun hMc a
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [tangentDerivation_apply, ← this]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  apply hf.et
  unfold Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc0, funext fun a => ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  rw [← hz (y a), tangentDerivation_apply]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem norm_jacobianAtOrigin_le_of_isContractivePolydiscMap (hf : IsUniversalPolydiscFiber B y η Ψ) (Ψ' : L →ₐ[k] MvPowerSeries σ P) (hc : IsContractivePolydiscMap B η Ψ') :
    ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => Ψ' (y a)‖ ≤ ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => Ψ (y a)‖ ∧
      (‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => Ψ (y a)‖ ≤ ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => Ψ' (y a)‖ → IsUniversalPolydiscFiber B y η Ψ') := by
  obtain ⟨τ, hτ, hτe⟩ := hf.univ P (AlgHom.id k P) (fun x => rfl) σ Ψ' (by rwa [AlgHom.id_comp])
  have hτe' : ∀ h, Ψ' h = subst τ (Ψ h) := fun h => by
    rw [hτe h]; congr 1
  have hτ1 : ∀ c, IsOrderAtLeast 1 (τ c) := fun c => isOrderAtLeast_one_iff.2 (hτ c).2
  have hlin : Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun a => Ψ' (y a)) = Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun a => Ψ (y a)) * Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin τ := by
    simp only [hτe']; exact jacobianAtOrigin_subst _ τ hτ1
  have hτn : ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin τ‖ ≤ 1 := norm_det_le_one _ (fun i j => (hτ i).1 _)
  have hpos : 0 < ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => Ψ (y a)‖ := norm_pos_iff.2 hf.et
  refine ⟨?_, fun hge => ?_⟩
  · rw [hlin, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hτn
  have hτ1n : ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin τ‖ = 1 := by
    refine le_antisymm hτn ?_
    rw [hlin, norm_mul] at hge
    exact (le_mul_iff_one_le_right hpos).1 hge
  refine ⟨hc, ?_, ?_⟩
  · rw [hlin]
    exact mul_ne_zero hf.et (fun h0 => by rw [h0, norm_zero] at hτ1n; exact zero_ne_one hτ1n)
  intro Q _ _ _ i hi σ' _ Ψ'' hctr
  obtain ⟨ρ, hρ, hρe⟩ := hf.univ Q i hi σ' Ψ'' hctr
  have hρ1 : ∀ c, IsOrderAtLeast 1 (ρ c) := fun c => isOrderAtLeast_one_iff.2 (hρ c).2
  set E : σ → MvPowerSeries σ Q := fun c => map (i : P →+* Q) (τ c) with hEdef
  have hE0 : ∀ c, constantCoeff (E c) = 0 := fun c => by
    simp [hEdef, constantCoeff_map, (hτ c).2]
  set A : Matrix σ σ Q := Matrix.of fun c l => coeff (Finsupp.single l 1) (E c) with hAdef
  have hE1 : ∀ c l, coeff (Finsupp.single l 1) (E c) = A c l := fun _ _ => rfl
  have hdetA : ‖A.det‖ = 1 := by
    have : A.det = Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin E := rfl
    rw [this, hEdef, jacobianAtOrigin_map, show ((i : P →+* Q) (Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin τ)) = i (Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin τ) from rfl, hi,
      hτ1n]
  have hEint : ∀ c, CoeffsNormLeOne (E c) := fun c I => by
    rw [hEdef]; simp only [coeff_map]
    show ‖i _‖ ≤ 1
    rw [hi]; exact (hτ c).1 I
  have hAint : ∀ c l, ‖A c l‖ ≤ 1 := fun c l => hEint c _
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 (fun h0 => by
    rw [h0, norm_zero] at hdetA; exact zero_ne_one hdetA))
  obtain ⟨hG1, -, hGr⟩ := formalInverse_spec hE0 hE1 hAB
  have hGint := coeffsNormLeOne_formalInverse hE0 hE1 hEint (norm_inv_apply_le_one A hAint hdetA)
  have hE1' : ∀ c, IsOrderAtLeast 1 (E c) := fun c => isOrderAtLeast_one_iff.2 (hE0 c)
  refine ⟨fun c => subst ρ (formalInverse E A A⁻¹ c), fun c => ⟨coeffsNormLeOne_subst hρ1 (fun d => (hρ d).1)
    (hGint c), isOrderAtLeast_one_iff.1 (isOrderAtLeast_subst hρ1 _ (hG1 c))⟩, fun h => ?_⟩
  have hρ'1 : ∀ c, IsOrderAtLeast 1 (subst ρ (formalInverse E A A⁻¹ c)) := fun c => isOrderAtLeast_subst hρ1 _ (hG1 c)
  have hsub : ∀ c, subst (fun d => subst ρ (formalInverse E A A⁻¹ d)) (E c) = ρ c := fun c => by
    rw [← subst_comp_subst_apply (hasSubst_of_isOrderAtLeast_one hG1) (hasSubst_of_isOrderAtLeast_one hρ1), hGr,
      subst_X (hasSubst_of_isOrderAtLeast_one hρ1)]
  rw [hρe h, hτe' h, map_subst (hasSubst_of_isOrderAtLeast_one hτ1),
    subst_comp_subst_apply (hasSubst_of_isOrderAtLeast_one hE1') (hasSubst_of_isOrderAtLeast_one hρ'1)]
  congr 1
  funext c
  exact (hsub c).symm

end

end Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers
