import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.PointClassDefinitionField
import Desingularization.LogResolution.HahnFieldEmbeddings.IsometricAutomorphismMoves
import Desingularization.LogResolution.HahnFieldEmbeddings.MovesOnPointsOver
open Set IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

theorem isLegal_move_of_algebraicIndependent {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜] [MulAction 𝒜 Y]
    [MulAction 𝒜 Ξ] {N n : ℕ} (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n) (i : I) (y : Y) {a' a'' : Fin N → κ}
    (hind : AlgebraicIndependent (S.L (S.xi y)) (Sum.elim a' a'')) :
    S.IsLegal (S.mv (i, true) a' y) a'' := by
  have hfin : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (S.L (S.xi y) : Set κ) := S.L_fin _
  have hgen := (Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).2 hind
  have h2 := ((Desingularization.AbsorbingWords.isGenericOver_sumElim_iff hfin).1 hgen).2
  have hA : (S.L (S.xi (S.mv (i, true) a' y)) : Set κ) ⊆
      (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure ((S.L (S.xi y) : Set κ) ∪ range a') := fun x hx =>
    Desingularization.AbsorbingWords.sup_adjoin_subset_closure_union _ _ (S.L_mv (i, true) a' y (hind.comp Sum.inl Sum.inl_injective) hx)
  exact (Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).1 (h2.of_subset_closure (hfin.union (Desingularization.AbsorbingWords.isRkFinite_range _ a')) hA)

theorem not_isRkFinite_matroid_fieldRange_of_mk_lt {k g κ : Type u} [Field k] [Field g] [Field κ] [Algebra k g] [Algebra k κ] (ι₀ : g →ₐ[k] κ)
    (hκ : Cardinal.aleph0 < Cardinal.mk κ) (hg : Cardinal.mk g < Cardinal.mk κ) :
    ¬ (AlgebraicIndependent.matroid ι₀.fieldRange κ).IsRkFinite univ := by
  have hle : Cardinal.mk ι₀.fieldRange ≤ Cardinal.mk g :=
    Cardinal.mk_le_of_surjective (f := fun c : g => (⟨ι₀ c, AlgHom.mem_fieldRange.2 ⟨c, rfl⟩⟩ : ι₀.fieldRange))
      (by rintro ⟨x, hx⟩; obtain ⟨c, rfl⟩ := AlgHom.mem_fieldRange.1 hx; exact ⟨c, rfl⟩)
  exact not_isRkFinite_univ_of_card_lt hκ (hle.trans_lt hg)

theorem not_isRkFinite_matroid_fieldRange_of_max_mk_lt {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra k κ] [Algebra g K]
    (ι₀ : g →ₐ[k] κ) (hroom : max (Cardinal.mk K) Cardinal.aleph0 < Cardinal.mk κ) :
    ¬ (AlgebraicIndependent.matroid ι₀.fieldRange κ).IsRkFinite univ :=
  not_isRkFinite_matroid_fieldRange_of_mk_lt ι₀ ((le_max_right _ _).trans_lt hroom)
    (((Cardinal.mk_le_of_injective (algebraMap g K).injective).trans (le_max_left _ _)).trans_lt hroom)

section
variable {k g κ : Type u} [Field k] [Field g] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
  [Algebra k g] [Algebra g K] [IsScalarTower k g K] {ι₀ : g →ₐ[k] κ} {N : ℕ}
variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K (normAbsoluteValue K) ι₀) (GradedClassOver K (normAbsoluteValue K) ι₀) I N n}

section
variable (hC : IsAttachedSystem T S) (t : I) (j₀ : Fin N) (ℓ ℓi : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
  (hact : ∀ {b a' Q Q'}, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) → (T t).IsTransformedEmbedding b a' Q Q' →
    Q' = (if b then ℓ else ℓi).act Q ![a' j₀])
include hC hact

theorem movePreservesIndex_of_preservesResidueClass (hgr : PreservesResidueClass ℓ) : S.MovePreservesIndex t := by
  intro y b hb
  obtain ⟨Q, hQ, gQ, rfl⟩ := exists_eq_pointClass y
  have cB : (fun j => (Desingularization.AbsorbingWords.RealHahnSeries.C (b j)).coeff 0) = b := funext fun j => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _
  obtain ⟨Q', hQ', gQ', hm, he⟩ :=
    exists_move_eq_pointClass hC t true (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (b j)) hQ gQ (by rw [cB]; exact hb)
  rw [cB] at he
  rw [he]
  have e := hact hQ hm
  simp only [if_true] at e
  subst e
  exact (index_pointClass_eq_of_sameGraded hC hQ hQ' gQ gQ' (hgr Q _ (isIsometricPoint_of_mem_pointsOver hQ) fun i => by
    fin_cases i; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _)).symm

theorem move_move_eq_move_of_eq_add (hadd : ∀ P s t, PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
      Desingularization.LogResolution.PushedBall.IsNear (ℓ.act (ℓ.act P ![t]) ![s]) (ℓ.act P ![s + t]))
    (y : PointClassOver K (normAbsoluteValue K) ι₀) (a a' a'' : Fin N → κ)
    (hind : AlgebraicIndependent (S.L (S.xi y)) (Sum.elim a a')) (hl : S.IsLegal y a'')
    (h0 : a'' j₀ = a j₀ + a' j₀) :
    S.mv (t, true) a' (S.mv (t, true) a y) = S.mv (t, true) a'' y := by
  obtain ⟨Q, hQ, gQ, rfl⟩ := exists_eq_pointClass y
  have cC : ∀ b : Fin N → κ, (fun j => (Desingularization.AbsorbingWords.RealHahnSeries.C (b j)).coeff 0) = b :=
    fun b => funext fun j => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _
  obtain ⟨Q₁, hQ₁, gQ₁, hm1, he1⟩ := exists_move_eq_pointClass hC t true (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (a j)) hQ gQ
    (by rw [cC]; exact hind.comp Sum.inl Sum.inl_injective)
  rw [cC] at he1
  obtain ⟨Q₂, hQ₂, gQ₂, hm2, he2⟩ := exists_move_eq_pointClass hC t true (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (a' j)) hQ₁ gQ₁
    (by rw [cC, ← he1]; exact isLegal_move_of_algebraicIndependent S t _ hind)
  rw [cC] at he2
  obtain ⟨Q₃, hQ₃, gQ₃, hm3, he3⟩ := exists_move_eq_pointClass hC t true (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (a'' j)) hQ gQ
    (by rw [cC]; exact hl)
  rw [cC] at he3
  rw [he1, he2, he3]
  refine pointClass_eq_of_isNear _ _ _ _ ?_
  have e1 := hact hQ hm1
  have e2 := hact hQ₁ hm2
  have e3 := hact hQ hm3
  simp only [if_true] at e1 e2 e3
  rw [e2, e1, e3, h0, map_add, add_comm (Desingularization.AbsorbingWords.RealHahnSeries.C (a j₀))]
  exact hadd Q _ _ (preservesValuation_of_mem_pointsOver hQ) (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _)

theorem exists_isLegal_move_ne_of_not_isNear {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1) (gK : HasResidueMap ι₀ (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hne : ¬ Desingularization.LogResolution.PushedBall.IsNear K.val (ℓ.act K.val ![a j₀])) :
    ∃ y a', S.IsLegal y a' ∧ S.mv (t, true) a' y ≠ y := by
  have hg := isGaussPoint_of_isGaussTuple hG
  have hl : S.IsLegal (pointClass (normAbsoluteValue K) K.val val_mem_pointsOver gK) (fun j => (a j).coeff 0) :=
    isLegal_of_isGaussPoint hC val_mem_pointsOver gK hg
  obtain ⟨Q', hQ', gQ', hm, he⟩ := exists_move_eq_pointClass hC t true hg.1 val_mem_pointsOver gK hl
  refine ⟨_, _, hl, fun h => hne ?_⟩
  rw [he] at h
  have e := hact val_mem_pointsOver hm
  simp only [if_true] at e
  rw [← e]
  exact (isNear_of_pointClass_eq h).symm

end

theorem movePreservesIndex_of_isResiduallyTrivial (hC : IsAttachedSystem T S) (t : I) {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (Φ : AutomorphismFamily κg K a) (hΦ : Φ.IsResiduallyTrivial) (hT : ∀ {b a' Q Q'}, (T t).IsTransformedEmbedding b a' Q Q' → Φ.MovesTo b a' Q Q') :
    S.MovePreservesIndex t := by
  intro y b hb
  obtain ⟨Q, hQ, gQ, rfl⟩ := exists_eq_pointClass y
  have cB : (fun j => (Desingularization.AbsorbingWords.RealHahnSeries.C (b j)).coeff 0) = b := funext fun j => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _
  obtain ⟨Q', hQ', gQ', hm, he⟩ :=
    exists_move_eq_pointClass hC t true (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (b j)) hQ gQ (by rw [cB]; exact hb)
  rw [cB] at he
  rw [he]
  refine (index_pointClass_eq_of_sameGraded hC hQ hQ' gQ gQ' fun f hf => ?_).symm
  obtain ⟨j, hj1, hj2, -, hj4⟩ := hT hm
  rw [hj4, ← hj2, if_pos rfl, ← map_sub, hj1, hj2, hQ f, normAbsoluteValue_apply]
  exact hΦ f f.2 (by simpa using hf)

theorem movesCompose_of_hasGroupLaw (hC : IsAttachedSystem T S) (t : I) {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (Φ : AutomorphismFamily κg K a)
    (hΦ : Φ.HasGroupLaw) (hT : ∀ {b a' Q Q'}, (T t).IsTransformedEmbedding b a' Q Q' → Φ.MovesTo b a' Q Q')
    (htr : ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K), HasResidueMap ι₀ Q → ∃ g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ f : K, (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) f = Q f) :
    S.MovesCompose t := by
  intro y a' a'' hind
  obtain ⟨Q, hQ, gQ, rfl⟩ := exists_eq_pointClass y
  obtain ⟨g, hg⟩ := htr Q hQ gQ
  obtain ⟨c, hc1, hgrp⟩ := hΦ
  set ginv : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) := g⁻¹
  have hinvQ : ∀ f : K, (ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (Q f) = f := fun f => by
    rw [← hg]; exact isometricAut_inv_apply_apply g _
  have htrQ : ((ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q = K.val :=
    AlgHom.ext fun f => hinvQ f
  have hback : ∀ P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (((g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp
      (((ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P)) = P :=
    fun P => AlgHom.ext fun f => isometricAut_apply_inv_apply g _
  set L₀ := S.L (S.xi (pointClass (normAbsoluteValue K) Q hQ gQ)) with hL₀
  have hfin : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (L₀ : Set κ) := S.L_fin _
  set A' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ := fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (a' i) with hA'
  set A'' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ := fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (a'' i) with hA''
  have cA' : (fun j => (A' j).coeff 0) = a' := funext fun j => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _
  have cA'' : (fun j => (A'' j).coeff 0) = a'' := funext fun j => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _
  have hQc : ∀ i, ‖Q (c i)‖ ≤ 1 := fun i => by
    have := hQ (c i); rw [this, normAbsoluteValue_apply]; exact hc1 i
  set cb : Fin N → κ := fun i => (Q (c i)).coeff 0 with hcb
  have hcbL : ∀ i, cb i ∈ L₀ := fun i => by
    show cb i ∈ (S.L (S.xi (pointClass (normAbsoluteValue K) Q hQ gQ)) : Set κ)
    rw [defField_index_pointClass_eq_residueFieldImage hC]; exact ⟨c i, hQc i, rfl⟩
  set m : Fin N → κ := fun i => a' i + a'' i + cb i * a' i * a'' i with hm
  have hgm := algebraicIndependent_elim_add_add_mul hfin hind hcbL
  have hl1 : S.IsLegal (pointClass (normAbsoluteValue K) Q hQ gQ) (fun j => (A' j).coeff 0) := by
    rw [cA']; exact hind.comp Sum.inl Sum.inl_injective
  obtain ⟨Q₁, hQ₁, gQ₁, hm1, he1⟩ := exists_move_eq_pointClass hC t true (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) hQ gQ hl1
  rw [cA'] at he1
  have hl2 : S.IsLegal (pointClass (normAbsoluteValue K) Q₁ hQ₁ gQ₁) (fun j => (A'' j).coeff 0) := by
    rw [cA'', ← he1]; exact isLegal_move_of_algebraicIndependent S t _ hind
  obtain ⟨Q₂, hQ₂, gQ₂, hm2, he2⟩ := exists_move_eq_pointClass hC t true (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) hQ₁ gQ₁ hl2
  rw [cA''] at he2
  set M : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ := fun i => A' i + A'' i + Q (c i) * A' i * A'' i with hM
  have hM1 : ∀ i, ‖M i‖ ≤ 1 := fun i => by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max
      _ _).trans (max_le (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _))) ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (hQc i) (norm_nonneg _) (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _)) (norm_nonneg _)
      (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _)
  have cM : (fun j => (M j).coeff 0) = m := funext fun i => by
    simp only [hM, Desingularization.AbsorbingWords.RealHahnSeries.coeff_add]
    rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul (by rw [norm_mul]; exact mul_le_one₀ (hQc i) (norm_nonneg _) (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _))
      (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _), Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul (hQc i) (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _)]
    simp [hA', hA'', hm, hcb]
  have hl3 : S.IsLegal (pointClass (normAbsoluteValue K) Q hQ gQ) (fun j => (M j).coeff 0) := by
    rw [cM]; exact hgm.comp Sum.inr Sum.inr_injective
  obtain ⟨Q₃, hQ₃, gQ₃, hm3, he3⟩ := exists_move_eq_pointClass hC t true hM1 hQ gQ hl3
  rw [cM] at he3
  have t1 := Desingularization.AbsorbingWords.GaussPointIsometries.isTransformedEmbedding_comp_isometricAut hm1 ginv
  have t2 := Desingularization.AbsorbingWords.GaussPointIsometries.isTransformedEmbedding_comp_isometricAut hm2 ginv
  have t3 := Desingularization.AbsorbingWords.GaussPointIsometries.isTransformedEmbedding_comp_isometricAut hm3 ginv
  rw [htrQ] at t1 t3
  have hgauss : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val
      (Fin.append (fun i => (ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (A' i))
        (fun i => (ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (A'' i))) 1 := by
    have hind' : AlgebraicIndependent (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q) (Sum.elim a' a'') :=
      algebraicIndependent_of_subset (residueIntermediateField_subset_defField_index hC Q hQ gQ) hind
    have e : (fun j => (Fin.append A' A'' j).coeff 0) = Sum.elim a' a'' ∘ finSumFinEquiv.symm :=
      funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [Fin.append_left, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd]; simp [hA']
        · rw [Fin.append_right, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd]; simp [hA'']
    have hG0 : Desingularization.AbsorbingWords.IsGaussPoint Q (Fin.append A' A'') := Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent
      (fun j => Fin.addCases (fun i => by rw [Fin.append_left]; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (a' i))
        (fun i => by rw [Fin.append_right]; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (a'' i)) j)
      (by rw [e]; exact hind'.comp _ finSumFinEquiv.symm.injective)
    have hG1 := Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_comp_of_isometry (j := ((ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ))
      (fun x => Desingularization.AbsorbingWords.isometricAut.norm_apply ginv x) hG0
    rw [htrQ] at hG1
    have e2 : (fun i => (ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (Fin.append A' A'' i)) =
        Fin.append (fun i => (ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (A' i))
          (fun i => (ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (A'' i)) :=
      funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [Fin.append_left, Fin.append_left]
        · rw [Fin.append_right, Fin.append_right]
    simp only [AlgEquiv.coe_toAlgHom] at hG1
    rw [e2] at hG1
    refine isGaussTuple_of_isGaussPoint hG1 fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left, Desingularization.AbsorbingWords.isometricAut.norm_apply, hA']
      exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_of_ne_zero (ne_zero_of_algebraicIndependent hind (Sum.inl i))
    · simp only [Fin.append_right, Desingularization.AbsorbingWords.isometricAut.norm_apply, hA'']
      exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_of_ne_zero (ne_zero_of_algebraicIndependent hind (Sum.inr i))
  have e3 : (fun i => (ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (M i)) = fun i =>
      (ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (A' i) + (ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (A'' i) +
        (c i : Desingularization.AbsorbingWords.RealHahnSeries κ) * (ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (A' i) * (ginv : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (A'' i) :=
    funext fun i => by simp only [hM, map_add, map_mul, hinvQ]
  rw [e3] at t3
  have hn := hgrp _ _ hgauss _ _ _ (hT t1) (hT t2) (hT t3)
  have hn' := (isNear_iff_isNear.1 hn).comp g
  rw [hback, hback] at hn'
  refine ⟨m, fun j => ?_, hgm, ?_⟩
  · have h1 : a' j ∈ adjoin ι₀.fieldRange (range a' ∪ range a'') := subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
    have h2 : a'' j ∈ adjoin ι₀.fieldRange (range a' ∪ range a'') := subset_adjoin _ _ (Or.inr ⟨j, rfl⟩)
    have h1' := (le_sup_right : adjoin ι₀.fieldRange (range a' ∪ range a'') ≤ L₀ ⊔ _) h1
    have h2' := (le_sup_right : adjoin ι₀.fieldRange (range a' ∪ range a'') ≤ L₀ ⊔ _) h2
    have h3' := (le_sup_left : L₀ ≤ L₀ ⊔ adjoin ι₀.fieldRange (range a' ∪ range a'')) (hcbL j)
    exact add_mem (add_mem h1' h2') (mul_mem (mul_mem h3' h1') h2')
  · rw [he1, he2, he3]
    exact pointClass_eq_of_isNear _ _ _ _ hn'

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
