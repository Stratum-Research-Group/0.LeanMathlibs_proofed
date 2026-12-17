import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MovesAndPointClasses
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GenericTuple
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [Algebra k (RealHahnSeriesField κ)] [Algebra k₀ κ] [Algebra k₀ k]
  [hTG : CoeffsInBaseField k₀ k κ] {K : IntermediateField k (RealHahnSeriesField κ)} {N : ℕ}
variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : MoveSystem k₀ κ (isometries k (RealHahnSeriesField κ)) (PointClass k κ (normAbsoluteValue K)) (GradedEmbedding k κ (normAbsoluteValue K)) I N n}

theorem isometries_inv_apply_apply (g : isometries k (RealHahnSeriesField κ)) (x : RealHahnSeriesField κ) :
    ((g⁻¹ : isometries k (RealHahnSeriesField κ)) : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) x) = x := by
  rw [← AlgEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]; rfl

theorem isometries_apply_inv_apply (g : isometries k (RealHahnSeriesField κ)) (x : RealHahnSeriesField κ) :
    (g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (((g⁻¹ : isometries k (RealHahnSeriesField κ)) : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) x) = x := by
  rw [← AlgEquiv.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel]; rfl

theorem algebraicIndependent_sum_elim_add_add_mul {L₀ : IntermediateField k₀ κ} (hfin : (algebraicMatroid k₀ κ).IsRkFinite (L₀ : Set κ))
    {a' a'' cb : Fin N → κ} (hind : AlgebraicIndependent L₀ (Sum.elim a' a''))
    (hcb : ∀ i, cb i ∈ L₀) :
    AlgebraicIndependent L₀ (Sum.elim a' fun i => a' i + a'' i + cb i * a' i * a'' i) := by
  set m := fun i => a' i + a'' i + cb i * a' i * a'' i with hm
  have hu : ∀ i, 1 + cb i * a' i ≠ 0 := fun i h0 => by
    have hc : cb i ≠ 0 := fun hc => by rw [hc, zero_mul, add_zero] at h0; exact one_ne_zero h0
    have e : a' i = algebraMap L₀ κ (-(⟨cb i, hcb i⟩ : L₀)⁻¹) := by
      change a' i = -(cb i)⁻¹
      field_simp
      linear_combination h0
    exact hind.transcendental (Sum.inl i) (by simp only [Sum.elim_inl]; rw [e]; exact isAlgebraic_algebraMap _)
  have hmem : ∀ {x : κ} (B : Set κ), x ∈ L₀ → x ∈ adjoin k₀ ((L₀ : Set κ) ∪ B) :=
    fun B hx => subset_adjoin k₀ _ (Or.inl hx)
  have hr : ∀ {J : Type} (f : J → κ) (j : J), f j ∈ adjoin k₀ ((L₀ : Set κ) ∪ range f) :=
    fun f j => subset_adjoin k₀ _ (Or.inr ⟨j, rfl⟩)
  rw [← isGeneric_intermediateField_iff_algebraicIndependent] at hind ⊢
  refine isGeneric_of_mem_adjoin hfin hind (fun j => ?_) (fun j => ?_)
  · rcases j with i | i
    · exact hr _ (Sum.inl i)
    · have h1 := hr (Sum.elim a' a'') (Sum.inl i)
      have h2 := hr (Sum.elim a' a'') (Sum.inr i)
      simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
      exact add_mem (add_mem h1 h2) (mul_mem (mul_mem (hmem _ (hcb i)) h1) h2)
  · rcases j with i | i
    · exact hr _ (Sum.inl i)
    · have h1 := hr (Sum.elim a' m) (Sum.inl i)
      have h2 := hr (Sum.elim a' m) (Sum.inr i)
      simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
      have e : a'' i = (m i - a' i) / (1 + cb i * a' i) := by
        rw [eq_div_iff (hu i), hm]; ring
      rw [e]
      exact div_mem (sub_mem h2 h1) (add_mem (one_mem _) (mul_mem (hmem _ (hcb i)) h1))

theorem isLegal_move_of_algebraicIndependent (i : I) (y : PointClass k κ (normAbsoluteValue K)) {a' a'' : Fin N → κ}
    (hind : AlgebraicIndependent (S.L (S.xi y)) (Sum.elim a' a'')) :
    S.IsLegal (S.mv (i, true) a' y) a'' := by
  have hfin : (algebraicMatroid k₀ κ).IsRkFinite (S.L (S.xi y) : Set κ) := S.L_fin _
  have hgen := (isGeneric_intermediateField_iff_algebraicIndependent _).2 hind
  have h2 := ((isGeneric_sumElim_iff hfin).1 hgen).2
  have hA : (S.L (S.xi (S.mv (i, true) a' y)) : Set κ) ⊆
      (algebraicMatroid k₀ κ).closure ((S.L (S.xi y) : Set κ) ∪ range a') := fun x hx =>
    sup_adjoin_subset_closure_union _ _ (S.L_mv (i, true) a' y (hind.comp Sum.inl Sum.inl_injective) hx)
  exact (isGeneric_intermediateField_iff_algebraicIndependent _).1 (h2.of_subset_closure (hfin.union (isRkFinite_range _ a')) hA)

theorem hasComposableMoves_of_hasGroupLaw (hC : IsAttachedSystem T S) (t : I) {a : Fin N → RealHahnSeriesField κ} (Φ : ParameterFamily K a) (hΦ : Φ.HasGroupLaw)
    (hT : ∀ {b a' Q Q'}, (T t).IsMove b a' Q Q' → Φ.IsTranslate b a' Q Q')
    (htr : ∀ Q ∈ pointsOverValuation k κ (normAbsoluteValue K), ∃ g : isometries k (RealHahnSeriesField κ), ∀ f : K, (g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) f = Q f) :
    S.HasComposableMoves t := by
  intro y a' a'' hind
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_pointClass y
  obtain ⟨g, hg⟩ := htr Q hQ
  obtain ⟨c, hc1, hgrp⟩ := hΦ
  set ginv : isometries k (RealHahnSeriesField κ) := g⁻¹
  have hinvQ : ∀ f : K, (ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (Q f) = f := fun f => by
    rw [← hg]; exact isometries_inv_apply_apply g _
  have htrQ : ((ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q = K.val :=
    AlgHom.ext fun f => hinvQ f
  have hback : ∀ P : K →ₐ[k] RealHahnSeriesField κ, (((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp
      (((ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp P)) = P :=
    fun P => AlgHom.ext fun f => isometries_apply_inv_apply g _
  set L₀ := S.L (S.xi (pointClass Q hQ)) with hL₀
  have hfin : (algebraicMatroid k₀ κ).IsRkFinite (L₀ : Set κ) := S.L_fin _
  set A' : Fin N → RealHahnSeriesField κ := fun i => RealHahnSeriesField.C (a' i) with hA'
  set A'' : Fin N → RealHahnSeriesField κ := fun i => RealHahnSeriesField.C (a'' i) with hA''
  have cA' : (fun j => (A' j).coeff 0) = a' := funext fun j => RealHahnSeriesField.coeff_C_zero _
  have cA'' : (fun j => (A'' j).coeff 0) = a'' := funext fun j => RealHahnSeriesField.coeff_C_zero _
  have hQc : ∀ i, ‖Q (c i)‖ ≤ 1 := fun i => by
    have := hQ (c i); rw [this, normAbsoluteValue_apply]; exact hc1 i
  set cb : Fin N → κ := fun i => (Q (c i)).coeff 0 with hcb
  have hcbL : ∀ i, cb i ∈ L₀ := fun i => by
    rw [hL₀, residueField_grade_pointClass hC]; exact ⟨c i, hQc i, rfl⟩
  set m : Fin N → κ := fun i => a' i + a'' i + cb i * a' i * a'' i with hm
  have hgm := algebraicIndependent_sum_elim_add_add_mul hfin hind hcbL
  have hl1 : S.IsLegal (pointClass Q hQ) (fun j => (A' j).coeff 0) := by
    rw [cA']; exact hind.comp Sum.inl Sum.inl_injective
  obtain ⟨Q₁, hQ₁, hm1, he1⟩ := exists_isMove_of_isLegal hC t true (fun j => RealHahnSeriesField.norm_C_le_one _) hQ hl1
  rw [cA'] at he1
  have hl2 : S.IsLegal (pointClass Q₁ hQ₁) (fun j => (A'' j).coeff 0) := by
    rw [cA'', ← he1]; exact isLegal_move_of_algebraicIndependent t _ hind
  obtain ⟨Q₂, hQ₂, hm2, he2⟩ := exists_isMove_of_isLegal hC t true (fun j => RealHahnSeriesField.norm_C_le_one _) hQ₁ hl2
  rw [cA''] at he2
  set M : Fin N → RealHahnSeriesField κ := fun i => A' i + A'' i + Q (c i) * A' i * A'' i with hM
  have hM1 : ∀ i, ‖M i‖ ≤ 1 := fun i => by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max
      _ _).trans (max_le (RealHahnSeriesField.norm_C_le_one _) (RealHahnSeriesField.norm_C_le_one _))) ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (hQc i) (norm_nonneg _) (RealHahnSeriesField.norm_C_le_one _)) (norm_nonneg _)
      (RealHahnSeriesField.norm_C_le_one _)
  have cM : (fun j => (M j).coeff 0) = m := funext fun i => by
    simp only [hM, RealHahnSeriesField.coeff_add]
    rw [coeff_zero_mul (by rw [norm_mul]; exact mul_le_one₀ (hQc i) (norm_nonneg _) (RealHahnSeriesField.norm_C_le_one _))
      (RealHahnSeriesField.norm_C_le_one _), coeff_zero_mul (hQc i) (RealHahnSeriesField.norm_C_le_one _)]
    simp [hA', hA'', hm, hcb]
  have hl3 : S.IsLegal (pointClass Q hQ) (fun j => (M j).coeff 0) := by
    rw [cM]; exact hgm.comp Sum.inr Sum.inr_injective
  obtain ⟨Q₃, hQ₃, hm3, he3⟩ := exists_isMove_of_isLegal hC t true hM1 hQ hl3
  rw [cM] at he3
  have t1 := isMove_comp hm1 ginv
  have t2 := isMove_comp hm2 ginv
  have t3 := isMove_comp hm3 ginv
  rw [htrQ] at t1 t3
  have hgauss : IsGaussTuple (normValuation (RealHahnSeriesField κ)) K.val
      (Fin.append (fun i => (ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (A' i))
        (fun i => (ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (A'' i))) 1 := by
    have hind' : AlgebraicIndependent (hTG.residueIntermediateField Q) (Sum.elim a' a'') := by
      rw [← residueField_grade_pointClass hC Q hQ]; exact hind
    have e : (fun j => (Fin.append A' A'' j).coeff 0) = Sum.elim a' a'' ∘ finSumFinEquiv.symm :=
      funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [Fin.append_left, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd]; simp [hA']
        · rw [Fin.append_right, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd]; simp [hA'']
    have hG0 : IsGaussPoint Q (Fin.append A' A'') := CoeffsInBaseField.isGaussPoint_of_algebraicIndependent
      (fun j => Fin.addCases (fun i => by rw [Fin.append_left]; exact RealHahnSeriesField.norm_C_le_one (a' i))
        (fun i => by rw [Fin.append_right]; exact RealHahnSeriesField.norm_C_le_one (a'' i)) j)
      (by rw [e]; exact hind'.comp _ finSumFinEquiv.symm.injective)
    have hG1 := isGaussPoint_comp (j := ((ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ))
      (fun x => isometries.norm_apply ginv x) hG0
    rw [htrQ] at hG1
    have e2 : (fun i => (ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (Fin.append A' A'' i)) =
        Fin.append (fun i => (ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (A' i))
          (fun i => (ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (A'' i)) :=
      funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [Fin.append_left, Fin.append_left]
        · rw [Fin.append_right, Fin.append_right]
    simp only [AlgEquiv.coe_toAlgHom] at hG1
    rw [e2] at hG1
    refine isGaussTuple_of_isGaussPoint hG1 fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left, isometries.norm_apply, hA']
      exact RealHahnSeriesField.norm_C (ne_zero_of_algebraicIndependent hind (Sum.inl i))
    · simp only [Fin.append_right, isometries.norm_apply, hA'']
      exact RealHahnSeriesField.norm_C (ne_zero_of_algebraicIndependent hind (Sum.inr i))
  have e3 : (fun i => (ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (M i)) = fun i =>
      (ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (A' i) + (ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (A'' i) +
        (c i : RealHahnSeriesField κ) * (ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (A' i) * (ginv : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (A'' i) :=
    funext fun i => by simp only [hM, map_add, map_mul, hinvQ]
  rw [e3] at t3
  have hn := hgrp _ _ hgauss _ _ _ (hT t1) (hT t2) (hT t3)
  have hn' := (isClose_iff_isNear.1 hn).comp_isometry g
  rw [hback, hback] at hn'
  refine ⟨m, fun j => ?_, hgm, ?_⟩
  · have h1 : a' j ∈ adjoin k₀ (range a' ∪ range a'') := subset_adjoin k₀ _ (Or.inl ⟨j, rfl⟩)
    have h2 : a'' j ∈ adjoin k₀ (range a' ∪ range a'') := subset_adjoin k₀ _ (Or.inr ⟨j, rfl⟩)
    have h1' := (le_sup_right : adjoin k₀ (range a' ∪ range a'') ≤ L₀ ⊔ _) h1
    have h2' := (le_sup_right : adjoin k₀ (range a' ∪ range a'') ≤ L₀ ⊔ _) h2
    have h3' := (le_sup_left : L₀ ≤ L₀ ⊔ adjoin k₀ (range a' ∪ range a'')) (hcbL j)
    exact add_mem (add_mem h1' h2') (mul_mem (mul_mem h3' h1') h2')
  · rw [he1, he2, he3]
    exact pointClass_eq_of_isNear _ _ hn'

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
