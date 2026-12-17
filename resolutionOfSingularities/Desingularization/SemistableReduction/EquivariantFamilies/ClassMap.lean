import Desingularization.SemistableReduction.EquivariantFamilies.WordBaseData
open Set MvPolynomial

namespace Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure

open Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

section
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ}

noncomputable def representative (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := (exists_eq_mkPointClassOver y).choose

theorem representative_mem_pointsOver (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : representative y ∈ Desingularization.AbsorbingWords.pointsOver k κ v := (exists_eq_mkPointClassOver y).choose_spec.choose

theorem mkPointClassOver_representative (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : Desingularization.AbsorbingWords.mkPointClassOver (representative y) (representative_mem_pointsOver y) = y :=
  (exists_eq_mkPointClassOver y).choose_spec.choose_spec.symm

end

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordBaseData S R sh)

namespace WordBaseData

noncomputable abbrev liftedDenominator : MvPolynomial (Fin (M * N + 1)) K := rename Fin.castSucc St.Ũ

theorem valuation_coeff_denominator_le_one (m : Fin (M * N) →₀ ℕ) : v (St.Ũ.coeff m) ≤ 1 := by
  have hg : Desingularization.AbsorbingWords.IsGaussPoint St.B.P₀ fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (St.α₀ i) := by
    refine Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) ?_
    have := (St.gen.comp Fin.castSucc (Fin.castSucc_injective _))
    have e : (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ ∘ Fin.castSucc) =
        fun i => (Desingularization.AbsorbingWords.RealHahnSeries.C (St.α₀ i)).coeff 0 := by
      funext i; simp
    rw [e] at this
    exact (Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField St.B.P₀)).1 this
  have h1 := hg.2 St.Ũ m
  have h2 : eval₂ (St.B.P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (St.α₀ i)) St.Ũ =
      evalAtPoint St.B.P₀ St.B.c₀ St.liftedDenominator := by
    rw [evalAtPoint_apply, eval₂_rename, St.hc₀]
    congr 1
    funext i; exact (constantParameters_castSucc _ _ i).symm
  rw [h2, St.B.adm.norm_U, St.hP₀] at h1
  exact h1

theorem evalAtPoint_liftedDenominator (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin (M * N) → κ) (s : κ) :
    evalAtPoint Q (constantParameters α s) St.liftedDenominator = eval₂ (Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (α i)) St.Ũ := by
  rw [evalAtPoint_apply, eval₂_rename]
  congr 1
  funext i; exact constantParameters_castSucc _ _ i

theorem coeff_zero_evalAtPoint_liftedDenominator {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (α : Fin (M * N) → κ) (s : κ) :
    (evalAtPoint Q (constantParameters α s) St.liftedDenominator).coeff 0 =
      ∑ m ∈ St.Ũ.support, (Q (St.Ũ.coeff m)).coeff 0 * ∏ i, α i ^ m i := by
  rw [St.evalAtPoint_liftedDenominator, Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eval₂ (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (fun m => (hQ _).trans_le (St.valuation_coeff_denominator_le_one m))]
  simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]

theorem norm_evalAtPoint_liftedDenominator_le_one {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (α : Fin (M * N) → κ) (s : κ) :
    ‖evalAtPoint Q (constantParameters α s) St.liftedDenominator‖ ≤ 1 := by
  rw [St.evalAtPoint_liftedDenominator]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.norm_eval₂_le_of_norm_coeff_le (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) zero_le_one
    fun m => (hQ _).trans_le (St.valuation_coeff_denominator_le_one m)

include hc in
theorem coeff_zero_representative_denominator_mem_defField (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (m : Fin (M * N) →₀ ℕ) :
    ((representative y) (St.Ũ.coeff m)).coeff 0 ∈ S.L (S.xi y) := by
  have h := hc.2.1 (representative y) (representative_mem_pointsOver y)
  rw [mkPointClassOver_representative] at h
  change _ ∈ (S.L (S.xi y) : Set κ)
  rw [h]
  exact ⟨_, (representative_mem_pointsOver y _).trans_le (St.valuation_coeff_denominator_le_one m), rfl⟩

noncomputable def reducedDenominator (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : MvPolynomial (Fin (M * N)) (S.L (S.xi y)) :=
  ∑ m ∈ St.Ũ.support, monomial m ⟨_, St.coeff_zero_representative_denominator_mem_defField hc y m⟩

theorem aeval_reducedDenominator (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ) :
    aeval α (St.reducedDenominator hc y) = ∑ m ∈ St.Ũ.support, ((representative y) (St.Ũ.coeff m)).coeff 0 * ∏ i, α i ^ m i :=
  Desingularization.AbsorbingWords.GaussPointIsometries.aeval_sum_monomial α _ _

theorem aeval_reducedDenominator_eq_coeff_zero (y : Desingularization.AbsorbingWords.PointClassOver k κ v) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hy : S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = S.xi y) (α : Fin (M * N) → κ) (s : κ) :
    aeval α (St.reducedDenominator hc y) = (evalAtPoint Q (constantParameters α s) St.liftedDenominator).coeff 0 := by
  rw [St.aeval_reducedDenominator, St.coeff_zero_evalAtPoint_liftedDenominator hQ]
  have hsg : Desingularization.AbsorbingWords.SameGraded (representative y) Q := by
    have h1 := hy
    rw [← mkPointClassOver_representative y, hc.1, hc.1] at h1
    exact (Quotient.exact h1).symm
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_sameGraded hsg ((representative_mem_pointsOver y _).trans_le (St.valuation_coeff_denominator_le_one m))]

theorem isAdmissible_constantParameters {y : Desingularization.AbsorbingWords.PointClassOver k κ v} {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hy : S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = S.xi y) {α : Fin (M * N) → κ} (s : κ) (h : aeval α (St.reducedDenominator hc y) ≠ 0) :
    IsAdmissible v St.liftedDenominator Q (constantParameters α s) := by
  refine ⟨fun f => hQ f, norm_constantParameters_le_one α s, norm_eq_one_of_coeff_zero_ne_zero (St.norm_evalAtPoint_liftedDenominator_le_one hQ α s) ?_⟩
  rwa [← St.aeval_reducedDenominator_eq_coeff_zero hc y hQ hy α s]

open Classical in
noncomputable def classMap (α : Fin (M * N) → κ) (s : κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : Desingularization.AbsorbingWords.PointClassOver k κ v :=
  if h : aeval α (St.reducedDenominator hc y) ≠ 0 then
    Desingularization.AbsorbingWords.mkPointClassOver (St.B.transportedPoint (St.isAdmissible_constantParameters hc (representative_mem_pointsOver y) (by rw [mkPointClassOver_representative]) s h))
      (fun f => St.B.norm_transportedPoint _ f)
  else y

theorem classMap_of_aeval_ne_zero {α : Fin (M * N) → κ} {y : Desingularization.AbsorbingWords.PointClassOver k κ v} (h : aeval α (St.reducedDenominator hc y) ≠ 0) (s : κ) :
    St.classMap hc α s y = Desingularization.AbsorbingWords.mkPointClassOver (St.B.transportedPoint (St.isAdmissible_constantParameters hc (representative_mem_pointsOver y) (by rw [mkPointClassOver_representative]) s h))
      (fun f => St.B.norm_transportedPoint _ f) := dif_pos h

theorem classMap_of_aeval_eq_zero {α : Fin (M * N) → κ} {y : Desingularization.AbsorbingWords.PointClassOver k κ v} (h : aeval α (St.reducedDenominator hc y) = 0) (s : κ) :
    St.classMap hc α s y = y := dif_neg (not_not.2 h)

theorem classMap_eq_mkPointClassOver_transportedPoint {y : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} {s : κ} (h : aeval α (St.reducedDenominator hc y) ≠ 0)
    {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hy : Desingularization.AbsorbingWords.mkPointClassOver Q hQ = y) {c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (ha : IsAdmissible v St.liftedDenominator Q c) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hcθ : ∀ i, ‖c i - constantParameters α s i‖ ≤ θ) :
    St.classMap hc α s y = Desingularization.AbsorbingWords.mkPointClassOver (St.B.transportedPoint ha) (fun f => St.B.norm_transportedPoint _ f) := by
  rw [St.classMap_of_aeval_ne_zero hc h]
  have hnear : Desingularization.AbsorbingWords.IsNear (representative y) Q := by
    have : Desingularization.AbsorbingWords.embeddingClass (representative y) = Desingularization.AbsorbingWords.embeddingClass Q := by
      have e := congrArg Subtype.val ((mkPointClassOver_representative y).trans hy.symm)
      exact e
    exact Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 this
  obtain ⟨θ', hθ', hQθ⟩ := hnear
  apply Subtype.ext
  change Desingularization.AbsorbingWords.embeddingClass _ = Desingularization.AbsorbingWords.embeddingClass _
  rw [Desingularization.AbsorbingWords.embeddingClass_eq_iff]
  refine ⟨max θ θ', max_lt hθ hθ', fun f => ?_⟩
  have := St.B.norm_transportedPoint_sub_le ha (St.isAdmissible_constantParameters hc (representative_mem_pointsOver y) (by rw [mkPointClassOver_representative]) s h) (le_max_of_le_left hθ0)
    (fun f => by
      refine (hQθ f).trans ?_
      rw [representative_mem_pointsOver y f]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (v.nonneg f))
    (fun i => (hcθ i).trans (le_max_left _ _)) f
  exact this

theorem mkPointClassOver_congr {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (e : Q = Q') (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hQ' : Q' ∈ Desingularization.AbsorbingWords.pointsOver k κ v) :
    Desingularization.AbsorbingWords.mkPointClassOver Q hQ = Desingularization.AbsorbingWords.mkPointClassOver Q' hQ' := by subst e; rfl

include hc in
theorem aeval_reducedDenominator_smul (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ) :
    aeval (fun i => S.res g (α i)) (St.reducedDenominator hc (g • y)) = S.res g (aeval α (St.reducedDenominator hc y)) := by
  have hQ' := comp_mem_pointsOver g (representative_mem_pointsOver y)
  have hy' : Desingularization.AbsorbingWords.mkPointClassOver _ hQ' = g • y := by rw [← smul_mkPointClassOver g (representative_mem_pointsOver y), mkPointClassOver_representative]
  rw [St.aeval_reducedDenominator_eq_coeff_zero hc (g • y) hQ' (by rw [hy']) _ 0,
    St.aeval_reducedDenominator_eq_coeff_zero hc y (representative_mem_pointsOver y) (by rw [mkPointClassOver_representative]) _ 0, St.coeff_zero_evalAtPoint_liftedDenominator hQ', St.coeff_zero_evalAtPoint_liftedDenominator (representative_mem_pointsOver y),
    map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · exact (hc.2.2.2.1 g _ ((representative_mem_pointsOver y _).trans_le (St.valuation_coeff_denominator_le_one m))).symm
  · simp only [map_pow]

theorem norm_aut_C_sub_C_toAut_lt_one (hc : IsAttachedSystem T S) (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (a : κ) :
    ‖(g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (Desingularization.AbsorbingWords.RealHahnSeries.C a) - Desingularization.AbsorbingWords.RealHahnSeries.C (S.res g a)‖ < 1 := by
  refine Desingularization.AbsorbingWords.GaussPointIsometries.norm_sub_lt_one_of_coeff_zero_eq ((Desingularization.AbsorbingWords.isometricAut.norm_apply g _).trans_le (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one a)) (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) ?_
  rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero, ← hc.2.2.2.1 g _ (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one a), Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]

theorem classMap_smul (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ) (s : κ)
    (h : aeval α (St.reducedDenominator hc y) ≠ 0) :
    St.classMap hc (fun i => S.res g (α i)) (S.res g s) (g • y) = g • St.classMap hc α s y := by
  have h' : aeval (fun i => S.res g (α i)) (St.reducedDenominator hc (g • y)) ≠ 0 := by
    rw [St.aeval_reducedDenominator_smul hc]; exact (map_ne_zero _).2 h
  have ha := St.isAdmissible_constantParameters hc (representative_mem_pointsOver y) (by rw [mkPointClassOver_representative]) s h
  have ha' := isAdmissible_algEquiv_comp (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (Desingularization.AbsorbingWords.isometricAut.norm_apply g) ha
  have hQ' := comp_mem_pointsOver g (representative_mem_pointsOver y)
  have hy' : Desingularization.AbsorbingWords.mkPointClassOver _ hQ' = g • y := by rw [← smul_mkPointClassOver g (representative_mem_pointsOver y), mkPointClassOver_representative]
  have hbound : ∀ i, ‖(g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (constantParameters α s i) - constantParameters (fun i => S.res g (α i)) (S.res g s) i‖ < 1 :=
    fun i => by
      induction i using Fin.lastCases with
      | last => rw [constantParameters_last, constantParameters_last]; exact norm_aut_C_sub_C_toAut_lt_one hc g s
      | cast i => rw [constantParameters_castSucc, constantParameters_castSucc]; exact norm_aut_C_sub_C_toAut_lt_one hc g (α i)
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i =>
    ‖(g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (constantParameters α s i) - constantParameters (fun i => S.res g (α i)) (S.res g s) i‖
  rw [St.classMap_eq_mkPointClassOver_transportedPoint hc h' hQ' hy' ha' (norm_nonneg _) (hbound i₁) hi₁, St.classMap_of_aeval_ne_zero hc h]
  apply Subtype.ext
  change Desingularization.AbsorbingWords.embeddingClass (St.B.transportedPoint ha') = g • Desingularization.AbsorbingWords.embeddingClass (St.B.transportedPoint ha)
  rw [Desingularization.AbsorbingWords.smul_embeddingClass, St.B.comp_transportedPoint ha _ (Desingularization.AbsorbingWords.isometricAut.norm_apply g)]

end WordBaseData

end

end Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure
