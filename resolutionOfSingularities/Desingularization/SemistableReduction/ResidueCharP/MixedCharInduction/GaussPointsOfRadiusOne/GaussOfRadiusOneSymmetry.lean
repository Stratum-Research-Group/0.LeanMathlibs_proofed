import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.AdditiveSystemFrobenius
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericIdentityPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PsiEquations
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PerturbedAdditiveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericLocusForward
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericLocusBackward
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericSolutionsDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IsometricConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GaussPointsOfRadiusOne.GaussOfRadiusOneFrobenius
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FrobeniusNormEstimates
open IntermediateField
open MvPolynomial
open scoped NNReal Matrix
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.BallForm.DynamicalFamily.GenericSolutions.GaussOfRadiusOne
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding preservesBallNorms_of_familyPoint_conj
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions hiding GenericSolutionsCorrespond
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne hiding isGaussOfRadiusOne_fst_of_snd isGaussOfRadiusOne_of_frobenius_relation isGaussOfRadiusOne_snd_of_fst
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem isGaussOfRadiusOne_inr_of_inl [hp : Fact p.Prime] (hp1 : ‖(p : Ω)‖ < 1) (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (Z : LaterGaussExtension Y) (t : Fin n)
    (σ θ : Fin X.e → Ω) (h0 : ∀ l, additiveSystemEval p X.D (scaledCoeffTableInl X Y t) σ l + additiveSystemEval p X.D (scaledCoeffTableInr X Y t) θ l = 0)
    (hσ : ∀ j, ‖σ j‖ ≤ 1) (hθ : ∀ j, ‖θ j‖ ≤ 1) (hG : IsGaussOfRadiusOne (FamilyConjugation.adjoinedField Z : Set Ω) σ) :
    IsGaussOfRadiusOne (FamilyConjugation.adjoinedField Z : Set Ω) θ := by
  obtain ⟨ε, hε, hrel⟩ := exists_frobenius_relation_of_additiveSystemEval hp.out.one_lt hGK t σ θ h0 hσ hθ
  have hM := leadingCoeffMatrix_apply_mem_and_norm_le_one hGK Z t
  have hMi := inv_apply_mem_and_norm_le_one_of_norm_det_eq_one _ _ hM (norm_det_leadingCoeffMatrix t)
  exact isGaussOfRadiusOne_of_frobenius_relation (p := p) hp1 X.D (FamilyConjugation.adjoinedField Z).toSubfield (-leadingCoeffMatrix X t) (-(leadingCoeffMatrix X t)⁻¹)
    (fun i j => ⟨neg_mem (hM i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hM i j).2⟩)
    (fun i j => ⟨neg_mem (hMi i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hMi i j).2⟩)
    (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_det_leadingCoeffMatrix t)]) σ θ ε hσ hε hrel hG

theorem isGaussOfRadiusOne_inl_of_inr [hp : Fact p.Prime] (hp1 : ‖(p : Ω)‖ < 1) (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (Z : LaterGaussExtension Y) (t : Fin n)
    (σ θ : Fin X.e → Ω) (h0 : ∀ l, additiveSystemEval p X.D (scaledCoeffTableInl X Y t) σ l + additiveSystemEval p X.D (scaledCoeffTableInr X Y t) θ l = 0)
    (hσ : ∀ j, ‖σ j‖ ≤ 1) (hθ : ∀ j, ‖θ j‖ ≤ 1) (hG : IsGaussOfRadiusOne (FamilyConjugation.adjoinedField Z : Set Ω) θ) :
    IsGaussOfRadiusOne (FamilyConjugation.adjoinedField Z : Set Ω) σ := by
  obtain ⟨ε, hε, hrel⟩ := exists_frobenius_relation_of_additiveSystemEval hp.out.one_lt hGK t σ θ h0 hσ hθ
  have hM := leadingCoeffMatrix_apply_mem_and_norm_le_one hGK Z t
  have hMi := inv_apply_mem_and_norm_le_one_of_norm_det_eq_one _ _ hM (norm_det_leadingCoeffMatrix t)
  set M := leadingCoeffMatrix X t
  have hw : (fun l => θ l ^ p ^ X.D) = (-M) *ᵥ (fun j => σ j ^ p ^ X.D) + ε := funext fun l => by
    rw [hrel l]; simp [Matrix.mulVec, dotProduct]
  have hv : (fun j => σ j ^ p ^ X.D) = (-M⁻¹) *ᵥ (fun l => θ l ^ p ^ X.D) + M⁻¹ *ᵥ ε := by
    rw [hw, Matrix.mulVec_add, Matrix.mulVec_mulVec, neg_mul_neg, Matrix.nonsing_inv_mul _ (isUnit_det_leadingCoeffMatrix t),
      Matrix.one_mulVec, Matrix.neg_mulVec]
    abel
  refine isGaussOfRadiusOne_of_frobenius_relation (p := p) hp1 X.D (FamilyConjugation.adjoinedField Z).toSubfield (-M⁻¹) (-M)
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
    rw [this]; simp [Matrix.mulVec, dotProduct]

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.BallForm.DynamicalFamily.GenericSolutions.GaussOfRadiusOne
