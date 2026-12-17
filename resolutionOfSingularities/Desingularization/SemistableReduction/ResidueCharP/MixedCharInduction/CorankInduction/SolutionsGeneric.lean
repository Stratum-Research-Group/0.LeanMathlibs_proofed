import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericSolutions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CorankInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.WordsConditionDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FrobeniusNormEstimates
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.GaussTupleSolutions
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions hiding solutionsGeneric
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound
section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem solutionsGeneric_of_isGaussTuple [CompleteSpace Ω] [Fact p.Prime] (hp1 : normValuation Ω (p : Ω) < 1) (hB : IsLargeExtension k Ω)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Y : PushedEmbedding X) : SolutionsGeneric Y := by
  intro t s hs hsR
  have hpn : ‖(p : Ω)‖ < 1 := FrobeniusNorm.norm_lt_one_of_normValuation_lt_one hp1
  have hsR' : ∀ i, ‖s i‖ ≤ ((Y.ru⁻¹ : ℝ≥0) : ℝ) := fun i => by
    rw [← coe_nnnorm]; exact_mod_cast hsR i
  set E := ContinuousDerivations.topologicalClosure (adjoinParams K a) with hE
  set ι : E →+* Ω := (E.val : E →+* Ω) with hι
  set R : ℝ := ((Y.ru⁻¹ : ℝ≥0) : ℝ) with hRdef
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hR : 1 < R := by
    rw [hRdef, NNReal.coe_inv]
    exact (one_lt_inv₀ (by exact_mod_cast Y.ru_pos)).2 (by exact_mod_cast Y.ru_lt)
  have hR0 : 0 < R := by linarith
  have hq0 : p ^ X.D ≠ 0 := pow_ne_zero _ (by omega)
  have hGy := gaussBound_pow_of_gaussBound ι hq0 (gaussBound_normalizedParameter_topologicalClosure Y)
  have hyn : ∀ i, ‖normalizedParameter Y i ^ p ^ X.D‖ = R ^ p ^ X.D := fun i => by
    rw [norm_pow, ← coe_nnnorm, nnnorm_normalizedParameter_eq_inv_radius]
  have hmem : ∀ l j, (X.ψ t l (Sum.inl j)).coeff X.D ∈ E := fun l j =>
    subset_closure (additiveSystem_coeff_mem_adjoinParams X t l _ X.D)
  let A : Matrix (Fin X.e) (Fin X.e) E := fun l j => ⟨_, hmem l j⟩
  have hA : ∀ l j, ι (A l j) = (X.ψ t l (Sum.inl j)).coeff X.D := fun l j => rfl
  have hdet : ι A.det = (Matrix.of fun l j => (X.ψ t l (Sum.inl j)).coeff X.D).det := by
    rw [RingHom.map_det]; rfl
  have hdet0 : A.det ≠ 0 := by
    intro h0
    have := (X.ψ_lead t).2
    rw [← hdet, h0, map_zero, norm_zero] at this
    exact zero_ne_one this
  have hNegInvMulNeg : (-A⁻¹) * (-A) = 1 := by
    rw [neg_mul_neg]; exact Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet0)
  have hM : ∀ l j, ‖ι ((-A) l j)‖ ≤ 1 := fun l j => by
    rw [Matrix.neg_apply, map_neg, norm_neg, hA]; exact norm_additiveSystem_coeff_le_one hB hga X t l _ X.D
  have hz : ∀ l, ∑ j, ι ((-A) l j) * s j ^ p ^ X.D = normalizedParameter Y l ^ p ^ X.D +
      ∑ j, ∑ i ∈ Finset.range X.D, id ((X.ψ t l j).coeff i) * Sum.elim s (normalizedParameter Y) j ^ p ^ i :=
    fun l => by
    have h := hs l
    rw [additiveSystemValue_eq_leading_add_lower p X.D (X.ψ t l) (X.ψ_deg t l) id rfl s (normalizedParameter Y)] at h
    have h2 : ∑ j, id ((X.ψ t l (Sum.inr j)).coeff X.D) * normalizedParameter Y j ^ p ^ X.D
        = normalizedParameter Y l ^ p ^ X.D := by
      simp only [id, (X.ψ_lead t).1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    rw [h2] at h
    simp only [Matrix.neg_apply, map_neg, hA, neg_mul, Finset.sum_neg_distrib, id] at h ⊢
    linear_combination -h
  have hδ : ∀ l, ‖∑ j, ∑ i ∈ Finset.range X.D,
      id ((X.ψ t l j).coeff i) * Sum.elim s (normalizedParameter Y) j ^ p ^ i‖ < R ^ p ^ X.D := fun l =>
    norm_lowerDegree_sum_lt hp hR (X.ψ t l) id (fun j i => norm_additiveSystem_coeff_le_one hB hga X t l j i) (Sum.elim s (normalizedParameter Y))
      (fun j => by
        cases j with
        | inl j => exact hsR' j
        | inr j => rw [Sum.elim_inr, ← coe_nnnorm, nnnorm_normalizedParameter_eq_inv_radius])
  have hGz := gaussBound_of_matrix_mul_eq_add_small ι (y := fun i => normalizedParameter Y i ^ p ^ X.D) (z := fun j => s j ^ p ^ X.D)
    (δ := fun l => ∑ j, ∑ i ∈ Finset.range X.D,
      id ((X.ψ t l j).coeff i) * Sum.elim s (normalizedParameter Y) j ^ p ^ i)
    (pow_pos hR0 _) hyn hδ hGy (-A) (-A⁻¹) hNegInvMulNeg hM hz
  have hGs := FrobeniusNorm.gaussBound_of_gaussBound_frobenius_pow ι (Fact.out : p.Prime) hpn X.D hR0.le hsR' hGz
  exact isGaussTuple_of_gaussBound (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinParams K a).val)
    (fun x => aut_mem_closure_adjoinParams (FF t) x.2) hsR' hGs

end
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.GaussTupleSolutions
