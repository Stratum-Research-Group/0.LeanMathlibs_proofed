import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ComposableMoves
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselizationFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianShape
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.coeff_add RealHahnSeriesField.norm_C RealHahnSeriesField.norm_C_le_one IsAttachedSystem CoeffsInBaseField CoeffsInBaseField.isGaussPoint_of_algebraicIndependent GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily hiding residueField_grade_pointClass exists_isMove_of_isLegal isGaussTuple_of_isGaussPoint isometries_apply_inv_apply isometries_inv_apply_apply isLegal_move_of_algebraicIndependent isClose_iff_isNear hasComposableMoves_of_hasGroupLaw normAbsoluteValue normAbsoluteValue_apply pointClass_eq_of_isNear
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding coeff_zero_mul isMove_comp exists_eq_pointClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GenericTuple
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] [Algebra k₀ κ]
  [hTG : CompatibleResidueGround k₀ k κ] {K : IntermediateField k (OfResidueField κ)} {N : ℕ}
variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ (normAbsoluteValue K)) (GradedEmbedding k κ (normAbsoluteValue K)) I N n}

theorem isometries_inv_apply_apply (g : isometries k (OfResidueField κ)) (x : OfResidueField κ) :
    ((g⁻¹ : isometries k (OfResidueField κ)) : OfResidueField κ ≃ₐ[k] OfResidueField κ) ((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) x) = x := by
  rw [← AlgEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]; rfl

theorem isometries_apply_inv_apply (g : isometries k (OfResidueField κ)) (x : OfResidueField κ) :
    (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (((g⁻¹ : isometries k (OfResidueField κ)) : OfResidueField κ ≃ₐ[k] OfResidueField κ) x) = x := by
  rw [← AlgEquiv.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel]; rfl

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

theorem hasComposableMoves_of_hasGroupLaw (hC : IsMoveSystemOfFamilies T S) (t : I) {a : Fin N → OfResidueField κ} (Φ : ParameterFamily K a) (hΦ : Φ.HasGroupLaw)
    (hT : ∀ {b a' Q Q'}, (T t).IsMove b a' Q Q' → Φ.IsTranslate b a' Q Q')
    (htr : ∀ Q ∈ pointsOver k κ (normAbsoluteValue K), ∃ g : isometries k (OfResidueField κ), ∀ f : K, (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) f = Q f) :
    S.HasComposableMoves t := by
  intro y a' a'' hind
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_toPointClass y
  obtain ⟨g, hg⟩ := htr Q hQ
  obtain ⟨c, hc1, hgrp⟩ := hΦ
  set ginv : isometries k (OfResidueField κ) := g⁻¹
  have hinvQ : ∀ f : K, (ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) (Q f) = f := fun f => by
    rw [← hg]; exact isometries_inv_apply_apply g _
  have htrQ : ((ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) : OfResidueField κ →ₐ[k] OfResidueField κ).comp Q = K.val :=
    AlgHom.ext fun f => hinvQ f
  have hback : ∀ P : K →ₐ[k] OfResidueField κ, (((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) : OfResidueField κ →ₐ[k] OfResidueField κ).comp
      (((ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) : OfResidueField κ →ₐ[k] OfResidueField κ).comp P)) = P :=
    fun P => AlgHom.ext fun f => isometries_apply_inv_apply g _
  set L₀ := S.L (S.xi (toPointClass Q hQ)) with hL₀
  have hfin : (algebraicMatroid k₀ κ).IsRkFinite (L₀ : Set κ) := S.L_fin _
  set A' : Fin N → OfResidueField κ := fun i => TeichmullerSeries.teichmullerHom (a' i) with hA'
  set A'' : Fin N → OfResidueField κ := fun i => TeichmullerSeries.teichmullerHom (a'' i) with hA''
  have cA' : (fun j => (A' j).coeff 0) = a' := funext fun j => TeichmullerSeries.coeff_teichmullerHom_zero _
  have cA'' : (fun j => (A'' j).coeff 0) = a'' := funext fun j => TeichmullerSeries.coeff_teichmullerHom_zero _
  have hQc : ∀ i, ‖Q (c i)‖ ≤ 1 := fun i => by
    have := hQ (c i); rw [this, normAbsoluteValue_apply]; exact hc1 i
  set cb : Fin N → κ := fun i => (Q (c i)).coeff 0 with hcb
  have hcbL : ∀ i, cb i ∈ L₀ := fun i => by
    rw [hL₀, residueField_grade_toPointClass hC]; exact ⟨c i, hQc i, rfl⟩
  set m : Fin N → κ := fun i => a' i + a'' i + cb i * a' i * a'' i with hm
  have hgm := algebraicIndependent_sum_elim_add_add_mul hfin hind hcbL
  have hl1 : S.IsLegal (toPointClass Q hQ) (fun j => (A' j).coeff 0) := by
    rw [cA']; exact hind.comp Sum.inl Sum.inl_injective
  obtain ⟨Q₁, hQ₁, hm1, he1⟩ := exists_isMove_and_move_eq hC t true (fun j => TeichmullerSeries.norm_teichmullerHom_le_one _) hQ hl1
  rw [cA'] at he1
  have hl2 : S.IsLegal (toPointClass Q₁ hQ₁) (fun j => (A'' j).coeff 0) := by
    rw [cA'', ← he1]; exact isLegal_move_of_algebraicIndependent t _ hind
  obtain ⟨Q₂, hQ₂, hm2, he2⟩ := exists_isMove_and_move_eq hC t true (fun j => TeichmullerSeries.norm_teichmullerHom_le_one _) hQ₁ hl2
  rw [cA''] at he2
  set M : Fin N → OfResidueField κ := fun i => A' i + A'' i + Q (c i) * A' i * A'' i with hM
  have hM1 : ∀ i, ‖M i‖ ≤ 1 := fun i => by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max
      _ _).trans (max_le (TeichmullerSeries.norm_teichmullerHom_le_one _) (TeichmullerSeries.norm_teichmullerHom_le_one _))) ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (hQc i) (norm_nonneg _) (TeichmullerSeries.norm_teichmullerHom_le_one _)) (norm_nonneg _)
      (TeichmullerSeries.norm_teichmullerHom_le_one _)
  have cM : (fun j => (M j).coeff 0) = m := funext fun i => by
    have hA1 : ‖A' i‖ ≤ 1 := TeichmullerSeries.norm_teichmullerHom_le_one _
    have hA2 : ‖A'' i‖ ≤ 1 := TeichmullerSeries.norm_teichmullerHom_le_one _
    have hp : ‖Q (c i) * A' i‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ (hQc i) (norm_nonneg _) hA1
    have hpp : ‖Q (c i) * A' i * A'' i‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hp (norm_nonneg _) hA2
    have hs : ‖A' i + A'' i‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hA1 hA2)
    simp only [hM]
    rw [coeff_zero_add hs hpp, coeff_zero_add hA1 hA2, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_mul hp hA2, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_mul (hQc i) hA1]
    simp [hA', hA'', hm, hcb]
  have hl3 : S.IsLegal (toPointClass Q hQ) (fun j => (M j).coeff 0) := by
    rw [cM]; exact hgm.comp Sum.inr Sum.inr_injective
  obtain ⟨Q₃, hQ₃, hm3, he3⟩ := exists_isMove_and_move_eq hC t true hM1 hQ hl3
  rw [cM] at he3
  have t1 := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isMove_comp hm1 ginv
  have t2 := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isMove_comp hm2 ginv
  have t3 := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.isMove_comp hm3 ginv
  rw [htrQ] at t1 t3
  have hgauss : IsGaussTuple (normValuation (OfResidueField κ)) K.val
      (Fin.append (fun i => (ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) (A' i))
        (fun i => (ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) (A'' i))) 1 := by
    have hind' : AlgebraicIndependent (hTG.residueFieldOfPoint Q) (Sum.elim a' a'') := by
      rw [← residueField_grade_toPointClass hC Q hQ]; exact hind
    have e : (fun j => (Fin.append A' A'' j).coeff 0) = Sum.elim a' a'' ∘ finSumFinEquiv.symm :=
      funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [Fin.append_left, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd]; simp [hA']
        · rw [Fin.append_right, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd]; simp [hA'']
    have hG0 : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.IsGaussPoint Q (Fin.append A' A'') := CompatibleResidueGround.isGaussPoint_of_algebraicIndependent
      (fun j => Fin.addCases (fun i => by rw [Fin.append_left]; exact TeichmullerSeries.norm_teichmullerHom_le_one (a' i))
        (fun i => by rw [Fin.append_right]; exact TeichmullerSeries.norm_teichmullerHom_le_one (a'' i)) j)
      (by rw [e]; exact hind'.comp _ finSumFinEquiv.symm.injective)
    have hG1 := isGaussPoint_comp (j := ((ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) : OfResidueField κ →ₐ[k] OfResidueField κ))
      (fun x => isometries.norm_apply ginv x) hG0
    rw [htrQ] at hG1
    have e2 : (fun i => (ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) (Fin.append A' A'' i)) =
        Fin.append (fun i => (ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) (A' i))
          (fun i => (ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) (A'' i)) :=
      funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [Fin.append_left, Fin.append_left]
        · rw [Fin.append_right, Fin.append_right]
    simp only [AlgEquiv.coe_toAlgHom] at hG1
    rw [e2] at hG1
    refine isGaussTuple_of_isGaussPoint hG1 fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left, isometries.norm_apply, hA']
      exact TeichmullerSeries.norm_teichmullerHom (ne_zero_of_algebraicIndependent hind (Sum.inl i))
    · simp only [Fin.append_right, isometries.norm_apply, hA'']
      exact TeichmullerSeries.norm_teichmullerHom (ne_zero_of_algebraicIndependent hind (Sum.inr i))
  have e3 : (fun i => (ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) (M i)) = fun i =>
      (ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) (A' i) + (ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) (A'' i) +
        (c i : OfResidueField κ) * (ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) (A' i) * (ginv : OfResidueField κ ≃ₐ[k] OfResidueField κ) (A'' i) :=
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
    exact toPointClass_eq_of_isNear _ _ hn'

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
