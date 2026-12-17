import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleOfGaussBound
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem solutionsGeneric [CompleteSpace Ω] [Fact p.Prime] [CharP k p] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω)
    (hga : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.SolutionsGeneric Y := by
  intro t s hs hsR
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hsR' : ∀ i, ‖s i‖ ≤ ((Y.ru⁻¹ : ℝ≥0) : ℝ) := fun i => by
    rw [← coe_nnnorm]; exact_mod_cast hsR i
  set E := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations.topologicalClosure (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) with hE
  set ι : E →+* Ω := (E.val : E →+* Ω) with hι
  set R : ℝ := ((Y.ru⁻¹ : ℝ≥0) : ℝ) with hRdef
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hR : 1 < R := by
    rw [hRdef, NNReal.coe_inv]
    exact (one_lt_inv₀ (by exact_mod_cast Y.ru_pos)).2 (by exact_mod_cast Y.ru_lt)
  have hR0 : 0 < R := by linarith
  have hq0 : p ^ X.D ≠ 0 := pow_ne_zero _ (by omega)
  have hGy := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.gaussBound_pow_of_gaussBound ι hq0 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.gaussBound_normalizedParameter_topologicalClosure Y)
  have hyn : ∀ i, ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i ^ p ^ X.D‖ = R ^ p ^ X.D := fun i => by
    rw [norm_pow, ← coe_nnnorm, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.nnnorm_normalizedParameter_eq_inv_radius]
  have hmem : ∀ l j, (X.ψ t l (Sum.inl j)).coeff X.D ∈ E := fun l j =>
    subset_closure (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.additiveSystem_coeff_mem_adjoinParams X t l _ X.D)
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
    rw [Matrix.neg_apply, map_neg, norm_neg, hA]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_additiveSystem_coeff_le_one hB hga X t l _ X.D
  have hz : ∀ l, ∑ j, ι ((-A) l j) * s j ^ p ^ X.D = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y l ^ p ^ X.D +
      ∑ j, ∑ i ∈ Finset.range X.D, id ((X.ψ t l j).coeff i) * Sum.elim s (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) j ^ p ^ i :=
    fun l => by
    have h := hs l
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.additiveSystemValue_eq_leading_add_lower p X.D (X.ψ t l) (X.ψ_deg t l) id rfl s (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y)] at h
    have h2 : ∑ j, id ((X.ψ t l (Sum.inr j)).coeff X.D) * Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y j ^ p ^ X.D
        = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y l ^ p ^ X.D := by
      simp only [id, (X.ψ_lead t).1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    rw [h2] at h
    simp only [Matrix.neg_apply, map_neg, hA, neg_mul, Finset.sum_neg_distrib, id] at h ⊢
    linear_combination -h
  have hδ : ∀ l, ‖∑ j, ∑ i ∈ Finset.range X.D,
      id ((X.ψ t l j).coeff i) * Sum.elim s (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) j ^ p ^ i‖ < R ^ p ^ X.D := fun l =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_lowerDegree_sum_lt hp hR (X.ψ t l) id (fun j i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_additiveSystem_coeff_le_one hB hga X t l j i) (Sum.elim s (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y))
      (fun j => by
        cases j with
        | inl j => exact hsR' j
        | inr j => rw [Sum.elim_inr, ← coe_nnnorm, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.nnnorm_normalizedParameter_eq_inv_radius])
  have hGz := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.gaussBound_of_matrix_mul_eq_add_small ι (y := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i ^ p ^ X.D) (z := fun j => s j ^ p ^ X.D)
    (δ := fun l => ∑ j, ∑ i ∈ Finset.range X.D,
      id ((X.ψ t l j).coeff i) * Sum.elim s (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) j ^ p ^ i)
    (pow_pos hR0 _) hyn hδ hGy (-A) (-A⁻¹) hNegInvMulNeg hM hz
  have hGs := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.gaussBound_of_gaussBound_pow_of_frobenius ι hq0 hR0.le (iterateFrobenius E p X.D) (iterateFrobenius Ω p X.D)
    (fun x => by simp [iterateFrobenius_def]) (fun c => by simp [iterateFrobenius_def]) hGz
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.isGaussTuple_of_gaussBound (((FF t).g : Ω →ₐ[k] Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).val)
    (fun x => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.aut_mem_closure_adjoinParams (FF t) x.2) hsR' hGs

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
