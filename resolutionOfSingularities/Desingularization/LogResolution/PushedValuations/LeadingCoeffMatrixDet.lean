import Desingularization.LogResolution.PushedValuations.ScaledCoeffTables
open IntermediateField MvPolynomial
open scoped NNReal Matrix
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem exists_frobenius_relation_of_additiveSystemEval (hp : 1 < p) (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) (σ θ : Fin X.e → Ω)
    (h0 : ∀ l, additiveSystemEval p X.D (scaledSourceCoeffTable X Y t) σ l + additiveSystemEval p X.D (scaledTargetCoeffTable X Y t) θ l = 0) (hσ : ∀ j, ‖σ j‖ ≤ 1)
    (hθ : ∀ j, ‖θ j‖ ≤ 1) : ∃ ε : Fin X.e → Ω, (∀ l, ‖ε l‖ < 1) ∧
      ∀ l, θ l ^ p ^ X.D = ∑ j, (-leadingCoeffMatrix X t) l j * σ j ^ p ^ X.D + ε l := by
  classical
  refine ⟨fun l => -((∑ j, ∑ i ∈ Finset.range X.D, scaledSourceCoeffTable X Y t l j i * σ j ^ p ^ i) +
    ∑ j, ∑ i ∈ Finset.range X.D, scaledTargetCoeffTable X Y t l j i * θ j ^ p ^ i), fun l => ?_, fun l => ?_⟩
  · rw [norm_neg]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (norm_sum_lowerDegree_lt_one p X.D hp (sourceCoeffTable X t id) (fun l j i => norm_coeff_additiveSystem_le_one hGK t l _ i) Y.u norm_gaussVariable_lt_one σ hσ l)
        (norm_sum_lowerDegree_lt_one p X.D hp (targetCoeffTable X t id) (fun l j i => norm_coeff_additiveSystem_le_one hGK t l _ i) Y.u norm_gaussVariable_lt_one θ hθ l))
  · have h := h0 l
    rw [additiveSystemEval_eq_leading_add_lower, additiveSystemEval_eq_leading_add_lower] at h
    have hA : ∀ j, scaledSourceCoeffTable X Y t l j X.D = leadingCoeffMatrix X t l j := fun j => by simp [scaledSourceCoeffTable, sourceCoeffTable, leadingCoeffMatrix]
    have hB : ∀ j, scaledTargetCoeffTable X Y t l j X.D = if l = j then 1 else 0 := fun j => by
      simp [scaledTargetCoeffTable, targetCoeffTable, (X.ψ_lead t).1 l j]
    simp only [hA, hB, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
    linear_combination h

theorem isUnit_det_leadingCoeffMatrix (t : Fin n) : IsUnit (leadingCoeffMatrix X t).det := by
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  have := norm_det_leadingCoeffMatrix (X := X) t
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem leadingCoeffMatrix_entries_mem_and_norm_le_one (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (Z : GaussExtension Y) (t : Fin n) :
    ∀ i j, leadingCoeffMatrix X t i j ∈ (FamilyEquivariance.adjoinedField Z).toSubfield ∧ ‖leadingCoeffMatrix X t i j‖ ≤ 1 := fun i j =>
  ⟨coeff_additiveSystem_mem_adjoinedField Z t i _ _, norm_coeff_additiveSystem_le_one hGK t i _ _⟩

theorem isGaussPointRadiusOne_target_of_source [hp : Fact p.Prime] [CharP Ω p] (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (Z : GaussExtension Y) (t : Fin n)
    (σ θ : Fin X.e → Ω) (h0 : ∀ l, additiveSystemEval p X.D (scaledSourceCoeffTable X Y t) σ l + additiveSystemEval p X.D (scaledTargetCoeffTable X Y t) θ l = 0)
    (hσ : ∀ j, ‖σ j‖ ≤ 1) (hθ : ∀ j, ‖θ j‖ ≤ 1) (hG : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) σ) :
    IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) θ := by
  obtain ⟨ε, hε, hrel⟩ := exists_frobenius_relation_of_additiveSystemEval hp.out.one_lt hGK t σ θ h0 hσ hθ
  have hM := leadingCoeffMatrix_entries_mem_and_norm_le_one hGK Z t
  have hMi := inv_entries_mem_and_norm_le_one _ _ hM (norm_det_leadingCoeffMatrix t)
  exact isGaussPointRadiusOne_of_frobenius_relation (p := p) X.D (FamilyEquivariance.adjoinedField Z).toSubfield (-leadingCoeffMatrix X t) (-(leadingCoeffMatrix X t)⁻¹)
    (fun i j => ⟨neg_mem (hM i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hM i j).2⟩)
    (fun i j => ⟨neg_mem (hMi i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hMi i j).2⟩)
    (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_det_leadingCoeffMatrix t)]) σ θ ε hσ hε hrel hG

theorem isGaussPointRadiusOne_source_of_target [hp : Fact p.Prime] [CharP Ω p] (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (Z : GaussExtension Y) (t : Fin n)
    (σ θ : Fin X.e → Ω) (h0 : ∀ l, additiveSystemEval p X.D (scaledSourceCoeffTable X Y t) σ l + additiveSystemEval p X.D (scaledTargetCoeffTable X Y t) θ l = 0)
    (hσ : ∀ j, ‖σ j‖ ≤ 1) (hθ : ∀ j, ‖θ j‖ ≤ 1) (hG : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) θ) :
    IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) σ := by
  obtain ⟨ε, hε, hrel⟩ := exists_frobenius_relation_of_additiveSystemEval hp.out.one_lt hGK t σ θ h0 hσ hθ
  have hM := leadingCoeffMatrix_entries_mem_and_norm_le_one hGK Z t
  have hMi := inv_entries_mem_and_norm_le_one _ _ hM (norm_det_leadingCoeffMatrix t)
  set M := leadingCoeffMatrix X t
  have hw : (fun l => θ l ^ p ^ X.D) = (-M) *ᵥ (fun j => σ j ^ p ^ X.D) + ε := funext fun l => by
    rw [hrel l]; simp [Matrix.mulVec, dotProduct]
  have hv : (fun j => σ j ^ p ^ X.D) = (-M⁻¹) *ᵥ (fun l => θ l ^ p ^ X.D) + M⁻¹ *ᵥ ε := by
    rw [hw, Matrix.mulVec_add, Matrix.mulVec_mulVec, neg_mul_neg, Matrix.nonsing_inv_mul _ (isUnit_det_leadingCoeffMatrix t),
      Matrix.one_mulVec, Matrix.neg_mulVec]
    abel
  refine isGaussPointRadiusOne_of_frobenius_relation (p := p) X.D (FamilyEquivariance.adjoinedField Z).toSubfield (-M⁻¹) (-M)
    (fun i j => ⟨neg_mem (hMi i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hMi i j).2⟩)
    (fun i j => ⟨neg_mem (hM i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hM i j).2⟩)
    (by rw [neg_mul_neg, Matrix.nonsing_inv_mul _ (isUnit_det_leadingCoeffMatrix t)]) θ σ (M⁻¹ *ᵥ ε) hθ (fun l => ?_)
    (fun l => ?_) hG
  · show ‖∑ j, M⁻¹ l j * ε j‖ < 1
    exact norm_sum_lt_of_forall_lt _ _ zero_lt_one fun j _ => by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hMi l j).2) (hε j)
  · have := congrFun hv l
    simp only [Pi.add_apply] at this
    rw [this]
    simp [Matrix.mulVec, dotProduct]

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
