import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericInverseSolutions
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.SolutionsGeneric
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
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions hiding inverseSolutionsGeneric
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound

section

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem inverseSolutionsGeneric_of_isGaussTuple [CompleteSpace Ω] [Fact p.Prime] (hp1 : normValuation Ω (p : Ω) < 1) (hB : IsLargeExtension k Ω)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Y : PushedEmbedding X) : InverseSolutionsGeneric Y := by
  intro t σ hs hsR
  have hpn : ‖(p : Ω)‖ < 1 := FrobeniusNorm.norm_lt_one_of_normValuation_lt_one hp1
  have hsR' : ∀ i, ‖σ i‖ ≤ ((Y.ru⁻¹ : ℝ≥0) : ℝ) := fun i => by
    rw [← coe_nnnorm]; exact_mod_cast hsR i
  have hgs : ∀ z, ‖(FF t).g.symm z‖ = ‖z‖ := fun z => by
    rw [← (FF t).iso, AlgEquiv.apply_symm_apply]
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
  have hmem : ∀ l j, (FF t).g.symm ((X.ψ t l (Sum.inl j)).coeff X.D) ∈ E := fun l j =>
    aut_symm_mem_closure_adjoinParams (FF t) (additiveSystem_coeff_mem_adjoinParams X t l _ X.D)
  let A : Matrix (Fin X.e) (Fin X.e) E := fun l j => ⟨_, hmem l j⟩
  have hA : ∀ l j, ι (A l j) = (FF t).g.symm ((X.ψ t l (Sum.inl j)).coeff X.D) := fun l j => rfl
  have hAn : ∀ l j, ‖ι (A l j)‖ ≤ 1 := fun l j => by
    rw [hA, hgs]; exact norm_additiveSystem_coeff_le_one hB hga X t l _ X.D
  have hdet : ι A.det =
      (FF t).g.symm (Matrix.of fun l j => (X.ψ t l (Sum.inl j)).coeff X.D).det := by
    rw [RingHom.map_det]
    exact (RingHom.map_det ((FF t).g.symm : Ω →+* Ω)
      (Matrix.of fun l j => (X.ψ t l (Sum.inl j)).coeff X.D)).symm
  have hdn : ‖ι A.det‖ = 1 := by rw [hdet, hgs]; exact (X.ψ_lead t).2
  have hdet0 : A.det ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hdn; exact zero_ne_one hdn
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet0)
  have hNegMulNegInv : (-A) * (-A⁻¹) = 1 := by
    rw [neg_mul_neg]; exact Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet0)
  have hM : ∀ l j, ‖ι ((-A⁻¹) l j)‖ ≤ 1 := fun l j => by
    rw [Matrix.neg_apply, map_neg, norm_neg]; exact GaussBound.norm_inv_apply_le_one ι A hAn hdn l j
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin X.e → Ω, lam = fun l => ∑ j, ∑ i ∈ Finset.range X.D,
      (fun z => (FF t).g.symm z) ((X.ψ t l j).coeff i) * Sum.elim (normalizedParameter Y) σ j ^ p ^ i :=
    ⟨_, rfl⟩
  have hzj : ∀ l, σ l ^ p ^ X.D = -(∑ m, ι (A l m) * normalizedParameter Y m ^ p ^ X.D) - lam l := fun l => by
    have h := hs l
    rw [additiveSystemValue_eq_leading_add_lower p X.D (X.ψ t l) (X.ψ_deg t l) (fun z => (FF t).g.symm z) (map_zero _)
      (normalizedParameter Y) σ] at h
    have hc1 : ∀ j, (FF t).g.symm ((X.ψ t l (Sum.inr j)).coeff X.D) = if l = j then 1 else 0 :=
      fun j => by
        rw [(X.ψ_lead t).1]; split_ifs <;> simp
    have h2 : ∑ j, (fun z => (FF t).g.symm z) ((X.ψ t l (Sum.inr j)).coeff X.D) * σ j ^ p ^ X.D =
        σ l ^ p ^ X.D := by
      simp only [hc1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h3 : lam l = ∑ j, ∑ i ∈ Finset.range X.D,
        (fun z => (FF t).g.symm z) ((X.ψ t l j).coeff i) * Sum.elim (normalizedParameter Y) σ j ^ p ^ i := by
      rw [hlam]
    rw [h2, ← h3] at h
    simp only [hA]
    linear_combination h
  have hz : ∀ l, ∑ j, ι ((-A⁻¹) l j) * σ j ^ p ^ X.D =
      normalizedParameter Y l ^ p ^ X.D + ∑ j, ι (A⁻¹ l j) * lam j := fun l => by
    have key : ∑ j, ι (A⁻¹ l j) * ∑ m, ι (A j m) * normalizedParameter Y m ^ p ^ X.D = normalizedParameter Y l ^ p ^ X.D :=
      congrFun (sum_mul_sum_eq_of_mul_eq_one ι A A⁻¹ hinv (fun m => normalizedParameter Y m ^ p ^ X.D)) l
    rw [← key, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hzj j, Matrix.neg_apply, map_neg]
    ring
  have hlamn : ∀ l, ‖lam l‖ < R ^ p ^ X.D := fun l => by
    rw [hlam]
    exact norm_lowerDegree_sum_lt hp hR (X.ψ t l) (fun z => (FF t).g.symm z)
      (fun j i => by rw [hgs]; exact norm_additiveSystem_coeff_le_one hB hga X t l j i)
      (Sum.elim (normalizedParameter Y) σ) (fun j => by
        cases j with
        | inl j => rw [Sum.elim_inl, ← coe_nnnorm, nnnorm_normalizedParameter_eq_inv_radius]
        | inr j => exact hsR' j)
  have hδ : ∀ l, ‖∑ j, ι (A⁻¹ l j) * lam j‖ < R ^ p ^ X.D := fun l =>
    norm_sum_lt_of_forall_norm_lt _ _ (pow_pos hR0 _) fun j _ => by
      rw [norm_mul]
      calc ‖ι (A⁻¹ l j)‖ * ‖lam j‖ ≤ 1 * ‖lam j‖ :=
            mul_le_mul_of_nonneg_right (GaussBound.norm_inv_apply_le_one ι A hAn hdn l j) (norm_nonneg _)
        _ < R ^ p ^ X.D := by rw [one_mul]; exact hlamn j
  have hGz := gaussBound_of_matrix_mul_eq_add_small ι (y := fun i => normalizedParameter Y i ^ p ^ X.D) (z := fun j => σ j ^ p ^ X.D)
    (δ := fun l => ∑ j, ι (A⁻¹ l j) * lam j) (pow_pos hR0 _) hyn hδ hGy (-A⁻¹) (-A) hNegMulNegInv hM hz
  have hGs := FrobeniusNorm.gaussBound_of_gaussBound_frobenius_pow ι (Fact.out : p.Prime) hpn X.D hR0.le hsR' hGz
  exact isGaussTuple_of_gaussBound (((FF t).g.symm : Ω →ₐ[k] Ω).comp (adjoinParams K a).val)
    (fun x => aut_symm_mem_closure_adjoinParams (FF t) x.2) hsR' hGs

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.PushedFamily.GaussTupleSolutions
