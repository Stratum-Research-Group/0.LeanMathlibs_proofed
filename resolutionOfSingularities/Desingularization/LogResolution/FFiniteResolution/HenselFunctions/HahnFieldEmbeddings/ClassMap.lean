import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.EvalShape
open Set MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}

namespace ShapeEvaluation

noncomputable def representative (y : PointClassOver K v ι₀) : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := (exists_eq_pointClass y).choose

theorem representative_mem_pointsOver (y : PointClassOver K v ι₀) : representative y ∈ Desingularization.AbsorbingWords.pointsOver k κ v := (exists_eq_pointClass y).choose_spec.choose

theorem hasResidueMap_representative (y : PointClassOver K v ι₀) : HasResidueMap ι₀ (representative y) := (exists_eq_pointClass y).choose_spec.choose_spec.choose

theorem pointClass_representative (y : PointClassOver K v ι₀) : pointClass v (representative y) (representative_mem_pointsOver y) (hasResidueMap_representative y) = y :=
  (exists_eq_pointClass y).choose_spec.choose_spec.choose_spec.symm

theorem pointClass_congr {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (e : Q = Q') (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hQ' : Q' ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (gQ : HasResidueMap ι₀ Q) (gQ' : HasResidueMap ι₀ Q') : pointClass v Q hQ gQ = pointClass v Q' hQ' gQ' := by subst e; rfl

theorem smul_pointClass (σ : isometriesFixingResidue k κ ι₀.fieldRange) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (gQ : HasResidueMap ι₀ Q) :
    σ • pointClass v Q hQ gQ = pointClass v _ (comp_mem_pointsOver (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) hQ) (gQ.comp σ) := rfl

end ShapeEvaluation

end

section
variable {k g K κ I : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [IsScalarTower k g K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}
  {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : ClassMapData S R sh)

namespace ClassMapData

noncomputable abbrev denominator : MvPolynomial (Fin (M * N + 1)) K := rename Fin.castSucc St.Ũ

theorem valuation_coeff_denominatorInParams_le_one (m : Fin (M * N) →₀ ℕ) : v (St.Ũ.coeff m) ≤ 1 := by
  have hg : Desingularization.AbsorbingWords.IsGaussPoint St.B.P₀ fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (St.α₀ i) := by
    refine Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) ?_
    have := (St.gen.comp Fin.castSucc (Fin.castSucc_injective _))
    have e : (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ ∘ Fin.castSucc) =
        fun i => (Desingularization.AbsorbingWords.RealHahnSeries.C (St.α₀ i)).coeff 0 := by
      funext i; simp
    rw [e] at this
    exact (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.isGenericOver_residueFieldImage_iff St.gP₀).1 this
  have h1 := hg.2 St.Ũ m
  have h2 : eval₂ (St.B.P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (St.α₀ i)) St.Ũ =
      evalAt St.B.P₀ St.B.c₀ St.denominator := by
    rw [evalAt_eq_eval₂, eval₂_rename, St.hc₀]
    congr 1
    funext i; exact (constParams_castSucc _ _ i).symm
  rw [h2, St.B.adm.norm_U, St.hP₀] at h1
  exact h1

theorem evalAt_denominator_eq_eval₂ (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin (M * N) → κ) (s : κ) :
    evalAt Q (constParams α s) St.denominator = eval₂ (Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (α i)) St.Ũ := by
  rw [evalAt_eq_eval₂, eval₂_rename]
  congr 1
  funext i; exact constParams_castSucc _ _ i

theorem coeff_zero_evalAt_denominator {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (α : Fin (M * N) → κ) (s : κ) :
    (evalAt Q (constParams α s) St.denominator).coeff 0 =
      ∑ m ∈ St.Ũ.support, (Q (St.Ũ.coeff m)).coeff 0 * ∏ i, α i ^ m i := by
  rw [St.evalAt_denominator_eq_eval₂, Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eval₂ (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (fun m => (hQ _).trans_le (St.valuation_coeff_denominatorInParams_le_one m))]
  simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]

theorem norm_evalAt_denominator_le_one {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (α : Fin (M * N) → κ) (s : κ) :
    ‖evalAt Q (constParams α s) St.denominator‖ ≤ 1 := by
  rw [St.evalAt_denominator_eq_eval₂]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.norm_eval₂_le_of_norm_coeff_le (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) zero_le_one
    fun m => (hQ _).trans_le (St.valuation_coeff_denominatorInParams_le_one m)

include hc in
theorem coeff_zero_representative_mem_defField (y : PointClassOver K v ι₀) (m : Fin (M * N) →₀ ℕ) :
    ((Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative y) (St.Ũ.coeff m)).coeff 0 ∈ S.L (S.xi y) := by
  have h := hc.2.1 (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative y) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative y)
  rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_representative] at h
  change _ ∈ (S.L (S.xi y) : Set κ)
  rw [h]
  exact ⟨_, (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y _).trans_le (St.valuation_coeff_denominatorInParams_le_one m), rfl⟩

noncomputable def reducedDenominator (y : PointClassOver K v ι₀) : MvPolynomial (Fin (M * N)) (S.L (S.xi y)) :=
  ∑ m ∈ St.Ũ.support, monomial m ⟨_, St.coeff_zero_representative_mem_defField hc y m⟩

theorem aeval_reducedDenominator (y : PointClassOver K v ι₀) (α : Fin (M * N) → κ) :
    aeval α (St.reducedDenominator hc y) = ∑ m ∈ St.Ũ.support, ((Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative y) (St.Ũ.coeff m)).coeff 0 * ∏ i, α i ^ m i :=
  Desingularization.AbsorbingWords.GaussPointIsometries.aeval_sum_monomial α _ _

theorem aeval_reducedDenominator_eq_coeff_evalAt (y : PointClassOver K v ι₀) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (gQ : HasResidueMap ι₀ Q)
    (hy : S.xi (pointClass v Q hQ gQ) = S.xi y) (α : Fin (M * N) → κ) (s : κ) :
    aeval α (St.reducedDenominator hc y) = (evalAt Q (constParams α s) St.denominator).coeff 0 := by
  rw [St.aeval_reducedDenominator, St.coeff_zero_evalAt_denominator hQ]
  have hsg : Desingularization.AbsorbingWords.SameGraded (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative y) Q := by
    have h1 : S.xi (pointClass v Q hQ gQ) = S.xi (pointClass v (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative y) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative y)) := by rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_representative]; exact hy
    exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.sameGraded_of_index_eq hc h1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_sameGraded hsg ((Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y _).trans_le (St.valuation_coeff_denominatorInParams_le_one m))]

theorem isAdmissible_constParams {y : PointClassOver K v ι₀} {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (gQ : HasResidueMap ι₀ Q)
    (hy : S.xi (pointClass v Q hQ gQ) = S.xi y) {α : Fin (M * N) → κ} (s : κ) (h : aeval α (St.reducedDenominator hc y) ≠ 0) :
    LetterSetup.IsAdmissible v St.denominator Q (constParams α s) := by
  refine ⟨fun f => hQ f, norm_constParams_le_one α s, norm_eq_one_of_coeff_zero_ne_zero (St.norm_evalAt_denominator_le_one hQ α s) ?_⟩
  rwa [← St.aeval_reducedDenominator_eq_coeff_evalAt hc y hQ gQ hy α s]

open Classical in
noncomputable def classMap (α : Fin (M * N) → κ) (s : κ) (y : PointClassOver K v ι₀) : PointClassOver K v ι₀ :=
  if h : aeval α (St.reducedDenominator hc y) ≠ 0 then
    pointClass v (St.B.pointOf (St.isAdmissible_constParams hc (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative y) (by rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_representative]) s h))
      (fun f => St.B.norm_pointOf _ f) (ResidueMap.of_sameGraded (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative y) (St.B.sameGraded_pointOf _))
  else y

theorem classMap_eq_of_aeval_ne_zero {α : Fin (M * N) → κ} {y : PointClassOver K v ι₀} (h : aeval α (St.reducedDenominator hc y) ≠ 0) (s : κ) :
    St.classMap hc α s y = pointClass v (St.B.pointOf (St.isAdmissible_constParams hc (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative y) (by rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_representative]) s h))
      (fun f => St.B.norm_pointOf _ f) (ResidueMap.of_sameGraded (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative y) (St.B.sameGraded_pointOf _)) := dif_pos h

theorem classMap_of_aeval_eq_zero {α : Fin (M * N) → κ} {y : PointClassOver K v ι₀} (h : aeval α (St.reducedDenominator hc y) = 0) (s : κ) :
    St.classMap hc α s y = y := dif_neg (not_not.2 h)

theorem classMap_eq_pointClass_of_isAdmissible {y : PointClassOver K v ι₀} {α : Fin (M * N) → κ} {s : κ} (h : aeval α (St.reducedDenominator hc y) ≠ 0)
    {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (gQ : HasResidueMap ι₀ Q) (hy : pointClass v Q hQ gQ = y)
    {c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ} (ha : LetterSetup.IsAdmissible v St.denominator Q c) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hcθ : ∀ i, ‖c i - constParams α s i‖ ≤ θ) :
    St.classMap hc α s y = pointClass v (St.B.pointOf ha) (fun f => St.B.norm_pointOf _ f) (ResidueMap.of_sameGraded gQ (St.B.sameGraded_pointOf ha)) := by
  rw [St.classMap_eq_of_aeval_ne_zero hc h]
  have hnear : Desingularization.AbsorbingWords.IsNear (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative y) Q := by
    have : Desingularization.AbsorbingWords.embeddingClass (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative y) = Desingularization.AbsorbingWords.embeddingClass Q := by
      have e := congrArg (fun z : PointClassOver K v ι₀ => z.1.1) ((Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_representative y).trans hy.symm)
      exact e
    exact Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 this
  obtain ⟨θ', hθ', hQθ⟩ := hnear
  have hθ'0 : 0 ≤ θ' := by
    have := hQθ 1
    rw [map_one, map_one, sub_self, norm_zero, norm_one, mul_one] at this
    exact this
  apply Subtype.ext
  apply Subtype.ext
  change Desingularization.AbsorbingWords.embeddingClass _ = Desingularization.AbsorbingWords.embeddingClass _
  rw [Desingularization.AbsorbingWords.embeddingClass_eq_iff]
  refine ⟨max θ θ', max_lt hθ hθ', fun f => ?_⟩
  have := St.B.norm_pointOf_sub_le ha (St.isAdmissible_constParams hc (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative y) (by rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_representative]) s h) (le_max_of_le_left hθ0)
    (fun f => by
      refine (hQθ f).trans ?_
      rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y f]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (v.nonneg f))
    (fun i => (hcθ i).trans (le_max_left _ _)) f
  exact this

include hc in
theorem aeval_reducedDenominator_smul (σ : isometriesFixingResidue k κ ι₀.fieldRange) (y : PointClassOver K v ι₀) (α : Fin (M * N) → κ) :
    aeval (fun i => S.res σ (α i)) (St.reducedDenominator hc (σ • y)) = S.res σ (aeval α (St.reducedDenominator hc y)) := by
  have hQ' := comp_mem_pointsOver (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y)
  have gQ' := (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative y).comp σ
  have hy' : pointClass v _ hQ' gQ' = σ • y := by rw [← Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.smul_pointClass σ (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative y), Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_representative]
  rw [St.aeval_reducedDenominator_eq_coeff_evalAt hc (σ • y) hQ' gQ' (by rw [hy']) _ 0,
    St.aeval_reducedDenominator_eq_coeff_evalAt hc y (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative y) (by rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_representative]) _ 0, St.coeff_zero_evalAt_denominator hQ',
    St.coeff_zero_evalAt_denominator (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y), map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · exact (hc.2.2.2.1 σ _ ((Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y _).trans_le (St.valuation_coeff_denominatorInParams_le_one m))).symm
  · simp only [map_pow]

theorem norm_isometricAut_C_sub_C_toAut_lt_one (hc : IsAttachedSystem T S) (σ : isometriesFixingResidue k κ ι₀.fieldRange) (a : κ) :
    ‖((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (Desingularization.AbsorbingWords.RealHahnSeries.C a) - Desingularization.AbsorbingWords.RealHahnSeries.C (S.res σ a)‖ < 1 := by
  refine Desingularization.AbsorbingWords.GaussPointIsometries.norm_sub_lt_one_of_coeff_zero_eq ((Desingularization.AbsorbingWords.isometricAut.norm_apply (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) _).trans_le (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one a)) (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) ?_
  rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero, ← hc.2.2.2.1 σ _ (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one a), Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]

theorem classMap_smul (σ : isometriesFixingResidue k κ ι₀.fieldRange) (y : PointClassOver K v ι₀) (α : Fin (M * N) → κ) (s : κ)
    (h : aeval α (St.reducedDenominator hc y) ≠ 0) :
    St.classMap hc (fun i => S.res σ (α i)) (S.res σ s) (σ • y) = σ • St.classMap hc α s y := by
  have h' : aeval (fun i => S.res σ (α i)) (St.reducedDenominator hc (σ • y)) ≠ 0 := by
    rw [St.aeval_reducedDenominator_smul hc]; exact (map_ne_zero _).2 h
  have ha := St.isAdmissible_constParams hc (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative y) (by rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_representative]) s h
  have ha' := isAdmissible_comp_algEquiv ((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (Desingularization.AbsorbingWords.isometricAut.norm_apply (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))) ha
  have hQ' := comp_mem_pointsOver (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y)
  have gQ' := (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative y).comp σ
  have hy' : pointClass v _ hQ' gQ' = σ • y := by rw [← Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.smul_pointClass σ (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver y) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative y), Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_representative]
  have hbound : ∀ i, ‖((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (constParams α s i) -
      constParams (fun i => S.res σ (α i)) (S.res σ s) i‖ < 1 := fun i => by
    induction i using Fin.lastCases with
    | last => rw [constParams_last, constParams_last]; exact norm_isometricAut_C_sub_C_toAut_lt_one hc σ s
    | cast i => rw [constParams_castSucc, constParams_castSucc]; exact norm_isometricAut_C_sub_C_toAut_lt_one hc σ (α i)
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i =>
    ‖((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (constParams α s i) - constParams (fun i => S.res σ (α i)) (S.res σ s) i‖
  rw [St.classMap_eq_pointClass_of_isAdmissible hc h' hQ' gQ' hy' ha' (norm_nonneg _) (hbound i₁) hi₁, St.classMap_eq_of_aeval_ne_zero hc h]
  apply Subtype.ext
  apply Subtype.ext
  change Desingularization.AbsorbingWords.embeddingClass (St.B.pointOf ha') = (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) • Desingularization.AbsorbingWords.embeddingClass (St.B.pointOf ha)
  rw [Desingularization.AbsorbingWords.smul_embeddingClass, St.B.comp_pointOf ha _ (Desingularization.AbsorbingWords.isometricAut.norm_apply (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)))]

variable {ι : Type}

noncomputable def wordClassMap (Λ : List (LetterSetup.Letter ι (M * N))) (x : ι → κ) (y : PointClassOver K v ι₀) : PointClassOver K v ι₀ :=
  Λ.foldr (fun l z => St.classMap hc (x ∘ l.1) (aeval x l.2) z) y

theorem wordClassMap_nil (x : ι → κ) (y : PointClassOver K v ι₀) : St.wordClassMap hc [] x y = y := rfl

theorem wordClassMap_cons (l : LetterSetup.Letter ι (M * N)) (Λ : List (LetterSetup.Letter ι (M * N))) (x : ι → κ)
    (y : PointClassOver K v ι₀) : St.wordClassMap hc (l :: Λ) x y = St.classMap hc (x ∘ l.1) (aeval x l.2) (St.wordClassMap hc Λ x y) :=
  rfl

theorem aeval_reducedDenominator_eq_of_index_eq {y z : PointClassOver K v ι₀} (h : S.xi z = S.xi y) (α : Fin (M * N) → κ) :
    aeval α (St.reducedDenominator hc z) = aeval α (St.reducedDenominator hc y) := by
  rw [St.aeval_reducedDenominator_eq_coeff_evalAt hc z (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver z) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative z) (by rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_representative]) α 0,
    St.aeval_reducedDenominator_eq_coeff_evalAt hc y (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver z) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative z) (by rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_representative, h]) α 0]

theorem index_classMap (α : Fin (M * N) → κ) (s : κ) (z : PointClassOver K v ι₀) : S.xi (St.classMap hc α s z) = S.xi z := by
  by_cases h : aeval α (St.reducedDenominator hc z) = 0
  · rw [St.classMap_of_aeval_eq_zero hc h]
  · rw [St.classMap_eq_of_aeval_ne_zero hc h]
    refine (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.index_eq_of_sameGraded hc (hP := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.representative_mem_pointsOver z) (gP := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.hasResidueMap_representative z) (St.B.sameGraded_pointOf _)).trans ?_
    rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_representative]

theorem index_wordClassMap (Λ : List (LetterSetup.Letter ι (M * N))) (x : ι → κ) (y : PointClassOver K v ι₀) :
    S.xi (St.wordClassMap hc Λ x y) = S.xi y := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih => rw [wordClassMap_cons, index_classMap, ih]

theorem aeval_toAut (σ : isometriesFixingResidue k κ ι₀.fieldRange) (x : ι → κ) (q : MvPolynomial ι ℤ) :
    aeval (fun i => S.res σ (x i)) q = S.res σ (aeval x q) :=
  (MvPolynomial.comp_aeval_apply (f := x) ((S.res σ : κ →+* κ).toIntAlgHom) q).symm

theorem wordClassMap_smul (Λ : List (LetterSetup.Letter ι (M * N))) (x : ι → κ) (y : PointClassOver K v ι₀)
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) (σ : isometriesFixingResidue k κ ι₀.fieldRange) :
    St.wordClassMap hc Λ (fun i => S.res σ (x i)) (σ • y) = σ • St.wordClassMap hc Λ x y := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih =>
    rw [wordClassMap_cons, wordClassMap_cons, ih fun l' hl' => hu l' (List.mem_cons_of_mem _ hl'), aeval_toAut]
    have hu' : aeval (x ∘ l.1) (St.reducedDenominator hc (St.wordClassMap hc Λ x y)) ≠ 0 := by
      rw [St.aeval_reducedDenominator_eq_of_index_eq hc (St.index_wordClassMap hc Λ x y)]; exact hu l List.mem_cons_self
    exact St.classMap_smul hc σ _ (x ∘ l.1) _ hu'

open Classical in
noncomputable def pointMove (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ) : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
  if h : LetterSetup.IsAdmissible v St.denominator Q c then St.B.pointOf h else Q

theorem pointMove_eq_pointOf {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : LetterSetup.IsAdmissible v St.denominator Q c) :
    St.pointMove Q c = St.B.pointOf h := dif_pos h

theorem sameGraded_pointMove (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.SameGraded Q (St.pointMove Q c) := by
  by_cases h : LetterSetup.IsAdmissible v St.denominator Q c
  · rw [St.pointMove_eq_pointOf h]; exact St.B.sameGraded_pointOf h
  · rw [pointMove, dif_neg h]; exact Desingularization.AbsorbingWords.SameGraded.refl Q

noncomputable def wordPointMap (Λ : List (LetterSetup.Letter ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) :
    K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Λ.foldr (fun l Q' => St.pointMove Q' (constParams (x ∘ l.1) (aeval x l.2))) Q

theorem wordPointMap_cons (l : LetterSetup.Letter ι (M * N)) (Λ : List (LetterSetup.Letter ι (M * N))) (x : ι → κ)
    (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) :
    St.wordPointMap (l :: Λ) x Q = St.pointMove (St.wordPointMap Λ x Q) (constParams (x ∘ l.1) (aeval x l.2)) := rfl

theorem sameGraded_wordPointMap (Λ : List (LetterSetup.Letter ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) :
    Desingularization.AbsorbingWords.SameGraded Q (St.wordPointMap Λ x Q) := by
  induction Λ with
  | nil => exact Desingularization.AbsorbingWords.SameGraded.refl Q
  | cons l Λ ih => exact ih.trans (St.sameGraded_pointMove _ _)

theorem wordPointMap_mem_pointsOver (Λ : List (LetterSetup.Letter ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) : St.wordPointMap Λ x Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v := fun f =>
  ((St.sameGraded_wordPointMap Λ x Q).norm_eq f).trans (hQ f)

theorem hasResidueMap_wordPointMap (Λ : List (LetterSetup.Letter ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (gQ : HasResidueMap ι₀ Q) :
    HasResidueMap ι₀ (St.wordPointMap Λ x Q) := ResidueMap.of_sameGraded gQ (St.sameGraded_wordPointMap Λ x Q)

include hc in
theorem index_pointClass_wordPointMap (Λ : List (LetterSetup.Letter ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (gQ : HasResidueMap ι₀ Q) :
    S.xi (pointClass v _ (St.wordPointMap_mem_pointsOver Λ x hQ) (St.hasResidueMap_wordPointMap Λ x gQ)) = S.xi (pointClass v Q hQ gQ) :=
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.index_eq_of_sameGraded hc (St.sameGraded_wordPointMap Λ x Q)

theorem wordClassMap_eq_pointClass_wordPointMap (Λ : List (LetterSetup.Letter ι (M * N))) (x : ι → κ) {y : PointClassOver K v ι₀}
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (gQ : HasResidueMap ι₀ Q) (hy : pointClass v Q hQ gQ = y) :
    St.wordClassMap hc Λ x y = pointClass v _ (St.wordPointMap_mem_pointsOver Λ x hQ) (St.hasResidueMap_wordPointMap Λ x gQ) := by
  induction Λ with
  | nil => exact hy.symm
  | cons l Λ ih =>
    rw [wordClassMap_cons, ih fun l' hl' => hu l' (List.mem_cons_of_mem _ hl')]
    have hxi : S.xi (pointClass v _ (St.wordPointMap_mem_pointsOver Λ x hQ) (St.hasResidueMap_wordPointMap Λ x gQ)) = S.xi y := by
      rw [St.index_pointClass_wordPointMap hc Λ x hQ gQ, hy]
    have hu' : aeval (x ∘ l.1) (St.reducedDenominator hc (pointClass v _ (St.wordPointMap_mem_pointsOver Λ x hQ) (St.hasResidueMap_wordPointMap Λ x gQ))) ≠ 0 := by
      rw [St.aeval_reducedDenominator_eq_of_index_eq hc hxi]; exact hu l List.mem_cons_self
    have ha := St.isAdmissible_constParams hc (St.wordPointMap_mem_pointsOver Λ x hQ) (St.hasResidueMap_wordPointMap Λ x gQ) rfl (aeval x l.2) hu'
    rw [St.classMap_eq_pointClass_of_isAdmissible hc hu' (St.wordPointMap_mem_pointsOver Λ x hQ) (St.hasResidueMap_wordPointMap Λ x gQ) rfl ha le_rfl zero_lt_one (fun i => by simp)]
    exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_congr (St.pointMove_eq_pointOf ha).symm _ _ _ _

end ClassMapData

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
