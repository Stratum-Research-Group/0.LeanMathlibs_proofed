import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GenericSolutions
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound

theorem GaussBound.norm_inv_apply_le_one {F : Type u} [NormedField F] [IsUltrametricDist F] {R : Type*} [Field R] (ι : R →+* F)
    {e : ℕ} (A : Matrix (Fin e) (Fin e) R) (hA : ∀ i j, ‖ι (A i j)‖ ≤ 1) (hd : ‖ι A.det‖ = 1) (i j : Fin e) :
    ‖ι (A⁻¹ i j)‖ ≤ 1 := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv, map_inv₀, norm_mul,
    norm_inv, hd, inv_one, one_mul]
  have h : ι (A.adjugate i j) = (ι.mapMatrix A).adjugate i j := by rw [← RingHom.map_adjugate]; rfl
  rw [h]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_adjugate_apply_le_one _ (fun a b => hA a b) i j

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem inverseSolutionsGeneric [CompleteSpace Ω] [Fact p.Prime] [CharP k p] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω)
    (hga : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.InverseSolutionsGeneric Y := by
  intro t σ hs hsR
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hsR' : ∀ i, ‖σ i‖ ≤ ((Y.ru⁻¹ : ℝ≥0) : ℝ) := fun i => by rw [← coe_nnnorm]; exact_mod_cast hsR i
  have hgs : ∀ z, ‖(FF t).g.symm z‖ = ‖z‖ := fun z => by
    rw [← (FF t).iso, AlgEquiv.apply_symm_apply]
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
  have hmem : ∀ l j, (FF t).g.symm ((X.ψ t l (Sum.inl j)).coeff X.D) ∈ E := fun l j =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.aut_symm_mem_closure_adjoinParams (FF t) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.additiveSystem_coeff_mem_adjoinParams X t l _ X.D)
  let A : Matrix (Fin X.e) (Fin X.e) E := fun l j => ⟨_, hmem l j⟩
  have hA : ∀ l j, ι (A l j) = (FF t).g.symm ((X.ψ t l (Sum.inl j)).coeff X.D) := fun l j => rfl
  have hAn : ∀ l j, ‖ι (A l j)‖ ≤ 1 := fun l j => by
    rw [hA, hgs]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_additiveSystem_coeff_le_one hB hga X t l _ X.D
  have hdet : ι A.det = (FF t).g.symm (Matrix.of fun l j => (X.ψ t l (Sum.inl j)).coeff X.D).det := by
    rw [RingHom.map_det]
    exact (RingHom.map_det ((FF t).g.symm : Ω →+* Ω) (Matrix.of fun l j => (X.ψ t l (Sum.inl j)).coeff X.D)).symm
  have hdn : ‖ι A.det‖ = 1 := by rw [hdet, hgs]; exact (X.ψ_lead t).2
  have hdet0 : A.det ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hdn; exact zero_ne_one hdn
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet0)
  have hNegMulNegInv : (-A) * (-A⁻¹) = 1 := by
    rw [neg_mul_neg]; exact Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet0)
  have hM : ∀ l j, ‖ι ((-A⁻¹) l j)‖ ≤ 1 := fun l j => by
    rw [Matrix.neg_apply, map_neg, norm_neg]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_inv_apply_le_one ι A hAn hdn l j
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin X.e → Ω, lam = fun l => ∑ j, ∑ i ∈ Finset.range X.D,
      (fun z => (FF t).g.symm z) ((X.ψ t l j).coeff i) * Sum.elim (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) σ j ^ p ^ i := ⟨_, rfl⟩
  have hzj : ∀ l, σ l ^ p ^ X.D = -(∑ m, ι (A l m) * Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y m ^ p ^ X.D) - lam l := fun l => by
    have h := hs l
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.additiveSystemValue_eq_leading_add_lower p X.D (X.ψ t l) (X.ψ_deg t l) (fun z => (FF t).g.symm z) (map_zero _) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) σ] at h
    have hc1 : ∀ j, (FF t).g.symm ((X.ψ t l (Sum.inr j)).coeff X.D) = if l = j then 1 else 0 := fun j => by
      rw [(X.ψ_lead t).1]; split_ifs <;> simp
    have h2 : ∑ j, (fun z => (FF t).g.symm z) ((X.ψ t l (Sum.inr j)).coeff X.D) * σ j ^ p ^ X.D =
        σ l ^ p ^ X.D := by
      simp only [hc1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h3 : lam l = ∑ j, ∑ i ∈ Finset.range X.D,
        (fun z => (FF t).g.symm z) ((X.ψ t l j).coeff i) * Sum.elim (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) σ j ^ p ^ i := by rw [hlam]
    rw [h2, ← h3] at h
    simp only [hA]
    linear_combination h
  have hz : ∀ l, ∑ j, ι ((-A⁻¹) l j) * σ j ^ p ^ X.D = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y l ^ p ^ X.D + ∑ j, ι (A⁻¹ l j) * lam j := fun l => by
    have key : ∑ j, ι (A⁻¹ l j) * ∑ m, ι (A j m) * Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y m ^ p ^ X.D = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y l ^ p ^ X.D :=
      congrFun (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.sum_mul_sum_eq_of_mul_eq_one ι A A⁻¹ hinv (fun m => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y m ^ p ^ X.D)) l
    rw [← key, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hzj j, Matrix.neg_apply, map_neg]
    ring
  have hlamn : ∀ l, ‖lam l‖ < R ^ p ^ X.D := fun l => by
    rw [hlam]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_lowerDegree_sum_lt hp hR (X.ψ t l) (fun z => (FF t).g.symm z) (fun j i => by rw [hgs]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_additiveSystem_coeff_le_one hB hga X t l j i)
      (Sum.elim (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y) σ) (fun j => by
        cases j with
        | inl j => rw [Sum.elim_inl, ← coe_nnnorm, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.nnnorm_normalizedParameter_eq_inv_radius]
        | inr j => exact hsR' j)
  have hδ : ∀ l, ‖∑ j, ι (A⁻¹ l j) * lam j‖ < R ^ p ^ X.D := fun l =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_sum_lt_of_forall_norm_lt _ _ (pow_pos hR0 _) fun j _ => by
      rw [norm_mul]
      calc ‖ι (A⁻¹ l j)‖ * ‖lam j‖ ≤ 1 * ‖lam j‖ :=
            mul_le_mul_of_nonneg_right (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_inv_apply_le_one ι A hAn hdn l j) (norm_nonneg _)
        _ < R ^ p ^ X.D := by rw [one_mul]; exact hlamn j
  have hGz := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.gaussBound_of_matrix_mul_eq_add_small ι (y := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i ^ p ^ X.D) (z := fun j => σ j ^ p ^ X.D)
    (δ := fun l => ∑ j, ι (A⁻¹ l j) * lam j) (pow_pos hR0 _) hyn hδ hGy (-A⁻¹) (-A) hNegMulNegInv hM hz
  have hGs := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.gaussBound_of_gaussBound_pow_of_frobenius ι hq0 hR0.le (iterateFrobenius E p X.D) (iterateFrobenius Ω p X.D)
    (fun x => by simp [iterateFrobenius_def]) (fun c => by simp [iterateFrobenius_def]) hGz
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.isGaussTuple_of_gaussBound (((FF t).g.symm : Ω →ₐ[k] Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).val) (fun x => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.aut_symm_mem_closure_adjoinParams (FF t) x.2) hsR' hGs

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
