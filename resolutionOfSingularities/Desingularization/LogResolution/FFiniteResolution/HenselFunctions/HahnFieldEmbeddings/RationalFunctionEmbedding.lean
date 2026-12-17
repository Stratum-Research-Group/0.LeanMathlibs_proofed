import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.PointClassDefinitionField
import Desingularization.LogResolution.AdjoinedVariables.ResidueRationalFunctions
open Set Polynomial
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.LogResolution.AdditiveWords.ResidueRationalFunction Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

section
variable {k g κ : Type u} [Field k] [Field g] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
  [Algebra k g] [Algebra g K] [IsScalarTower k g K] {ι₀ : g →ₐ[k] κ} {N : ℕ}
variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)]
  {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K (normAbsoluteValue K) ι₀) (GradedClassOver K (normAbsoluteValue K) ι₀) I N n}

theorem exists_index_pointClass_eq (hC : IsAttachedSystem T S) (x : GradedClassOver K (normAbsoluteValue K) ι₀) :
    ∃ Q hQ gQ, S.xi (pointClass (normAbsoluteValue K) Q hQ gQ) = x := by
  obtain ⟨Q, hQ, e, gQ⟩ := x.2
  exact ⟨Q, hQ, gQ, Subtype.ext (by rw [hC.1, ← e])⟩

theorem residue_mem_defField (hC : IsAttachedSystem T S) {ω : K} (hω : normAbsoluteValue K ω ≤ 1) (x : GradedClassOver K (normAbsoluteValue K) ι₀) :
    residueAt ω x.1 ∈ S.L x := by
  obtain ⟨Q, hQ, gQ, e⟩ := exists_index_pointClass_eq hC x
  show residueAt ω x.1 ∈ (S.L x : Set κ)
  rw [← e, hC.2.1 Q hQ gQ, hC.1, residueAt_mk hω Q hQ]
  exact ⟨ω, by rw [hQ ω]; exact hω, rfl⟩

theorem residueAut_residue_eq (hC : IsAttachedSystem T S) {ω : K} (hω : normAbsoluteValue K ω ≤ 1) (σ : isometriesFixingResidue k κ ι₀.fieldRange)
    (x : GradedClassOver K (normAbsoluteValue K) ι₀) : S.res σ (residueAt ω x.1) = residueAt ω (σ • x).1 := by
  set Q := (Quotient.out x.1).1
  have hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) := (Quotient.out x.1).2
  have hQω : ‖Q ω‖ ≤ 1 := by rw [hQ ω]; exact hω
  have e : x.1 = Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ (normAbsoluteValue K)) ⟨Q, hQ⟩ := (Quotient.out_eq x.1).symm
  have hgQ : (((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) :=
    fun f => (Desingularization.AbsorbingWords.isometricAut.norm_apply _ (Q f)).trans (hQ f)
  have e2 : (σ • x).1 = Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ (normAbsoluteValue K))
      ⟨(((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q, hgQ⟩ := by
    rw [GradedClassOver.coe_smul]
    conv_lhs => rw [e]
    rfl
  rw [e2, residueAt_mk hω _ hgQ]
  unfold residueAt
  rw [hC.2.2.2.1 σ _ hQω]
  rfl

theorem normAbsoluteValue_le_one_of_forall_aeval_eq_one {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1) : normAbsoluteValue K ω ≤ 1 := by
  have := hT X X_ne_zero
  rw [aeval_X] at this
  exact this.le

noncomputable def polynomialEmbedding (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (x : GradedClassOver K (normAbsoluteValue K) ι₀) : k[X] →+* S.L x :=
  (eval₂RingHom (algebraMap k κ) (residueAt ω x.1)).codRestrict (S.L x).toSubfield fun p => by
    change eval₂ (algebraMap k κ) (residueAt ω x.1) p ∈ S.L x
    induction p using Polynomial.induction_on with
    | C a =>
      rw [eval₂_C]
      have : algebraMap k κ a = algebraMap ι₀.fieldRange κ (algebraMap k ι₀.fieldRange a) := rfl
      rw [this]; exact (S.L x).algebraMap_mem _
    | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
    | monomial m a _ =>
      rw [eval₂_mul, eval₂_C, eval₂_X_pow]
      have : algebraMap k κ a = algebraMap ι₀.fieldRange κ (algebraMap k ι₀.fieldRange a) := rfl
      rw [this]
      exact mul_mem ((S.L x).algebraMap_mem _) (pow_mem (residue_mem_defField hC (normAbsoluteValue_le_one_of_forall_aeval_eq_one hT) x) _)

theorem coe_polynomialEmbedding (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (x : GradedClassOver K (normAbsoluteValue K) ι₀) (p : k[X]) : ((polynomialEmbedding hC hT x p : S.L x) : κ) = aeval (residueAt ω x.1) p := rfl

noncomputable def ratFuncEmbedding (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (x : GradedClassOver K (normAbsoluteValue K) ι₀) : RatFunc k →+* S.L x :=
  RatFunc.liftRingHom (polynomialEmbedding hC hT x)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (by
      rw [injective_iff_map_eq_zero]
      intro p hp
      by_contra hne
      apply aeval_residueAt_ne_zero hT x.1 hne
      have := congrArg (fun z : S.L x => (z : κ)) hp
      simpa [coe_polynomialEmbedding] using this))

theorem coe_ratFuncEmbeddingOfGraded (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (x : GradedClassOver K (normAbsoluteValue K) ι₀) (c : RatFunc k) :
    ((ratFuncEmbedding hC hT x c : S.L x) : κ) = aeval (residueAt ω x.1) c.num / aeval (residueAt ω x.1) c.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom c]
  unfold ratFuncEmbedding
  rw [RatFunc.liftRingHom_apply_div, IntermediateField.coe_div, coe_polynomialEmbedding, coe_polynomialEmbedding]

noncomputable def ratFuncEmbeddingClass (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (y : PointClassOver K (normAbsoluteValue K) ι₀) : RatFunc k →+* S.L (S.xi y) := ratFuncEmbedding hC hT (S.xi y)

theorem ratFuncEmbedding_congr (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (y y' : PointClassOver K (normAbsoluteValue K) ι₀) (c : RatFunc k) (h : S.xi y = S.xi y') :
    ((ratFuncEmbeddingClass hC hT y c : S.L (S.xi y)) : κ) = ratFuncEmbeddingClass hC hT y' c := by
  unfold ratFuncEmbeddingClass
  rw [coe_ratFuncEmbeddingOfGraded, coe_ratFuncEmbeddingOfGraded, h]

theorem residueAut_ratFuncEmbedding (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (σ : isometriesFixingResidue k κ ι₀.fieldRange) (y : PointClassOver K (normAbsoluteValue K) ι₀) (c : RatFunc k) :
    S.res σ ((ratFuncEmbeddingClass hC hT y c : S.L (S.xi y)) : κ) = ratFuncEmbeddingClass hC hT (σ • y) c := by
  unfold ratFuncEmbeddingClass
  rw [coe_ratFuncEmbeddingOfGraded, coe_ratFuncEmbeddingOfGraded, map_div₀, S.xi_smul, ← residueAut_residue_eq hC (normAbsoluteValue_le_one_of_forall_aeval_eq_one hT) σ (S.xi y)]
  congr 1 <;> exact (aeval_algHom_apply ((S.res σ).toAlgHom.restrictScalars k) _ _).symm

theorem norm_le_one_and_coeff_zero_ratFunc (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gP : HasResidueMap ι₀ P) (c : RatFunc k) :
    ‖P (ratFuncAlgHom hT c)‖ ≤ 1 ∧ (P (ratFuncAlgHom hT c)).coeff 0 = ((ratFuncEmbeddingClass hC hT (pointClass (normAbsoluteValue K) P hP gP) c : S.L _) : κ) := by
  have hω := normAbsoluteValue_le_one_of_forall_aeval_eq_one hT
  have hPω : ‖P ω‖ ≤ 1 := by rw [hP ω]; exact hω
  have e : P (ratFuncAlgHom hT c) = aeval (P ω) c.num / aeval (P ω) c.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom c]
    unfold ratFuncAlgHom
    rw [RatFunc.liftAlgHom_apply_div, map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply]
  have hd : ‖aeval (P ω) c.denom‖ = 1 := by
    rw [aeval_algHom_apply, hP]; exact hT _ (RatFunc.denom_ne_zero c)
  have hdiv := norm_div_le_one_and_coeff_zero (norm_aeval_le_one_and_coeff_zero hPω c.num).1 hd
  refine ⟨by rw [e]; exact hdiv.1, ?_⟩
  unfold ratFuncEmbeddingClass
  rw [e, hdiv.2, (norm_aeval_le_one_and_coeff_zero hPω _).2, (norm_aeval_le_one_and_coeff_zero hPω _).2, coe_ratFuncEmbeddingOfGraded, hC.1, residueAt_mk hω P hP]

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
