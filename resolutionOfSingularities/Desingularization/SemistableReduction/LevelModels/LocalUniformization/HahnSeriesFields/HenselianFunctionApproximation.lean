import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AffineSubstitution
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianFunctions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MultivariateHensel Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselSolutions

variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)
  {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem exists_mvPolynomial_norm_sub_le_of_isHenselianFunction (hB : HenselianFunctionsForCompleteAlgClosed.{u}) {e : ℕ} (f : (MvPolynomial (Fin e) v.integer →+* F) → F)
    (hf : IsHenselianFunction (extendedMaximalIdeal v v.integer e) f) (ϖ : v.integer) (hϖ0 : ϖ ≠ 0) (hϖ1 : v (ϖ : K) < 1) :
    ∃ q : MvPolynomial (Fin e) v.integer, ∀ (P : v.integer →+* F) (s : Fin e → F),
      (∀ r : v.integer, ‖P r‖₊ = v (r : K)) → (∀ i, ‖s i‖ ≤ 1) → ‖f (evalPoint P s) - evalPoint P s q‖ ≤ ‖P ϖ‖ := by
  obtain ⟨a₀, p, z, _, hf⟩ := hf
  classical
  have hm : ∀ {q : MvPolynomial (Fin e) v.integer}, HasSmallCoeffs v q → q ∈ extendedMaximalIdeal v v.integer e :=
    fun h => mem_extendedMaximalIdeal_of_valuation_coeff_lt_one v _ _ h
  obtain ⟨u, hu⟩ := p.hJ
  obtain ⟨c, hc, hcd⟩ := exists_isUnit_hasSmallCoeffs_sub_C v _ _ (hasSmallCoeffs_of_mem_extendedMaximalIdeal v _ hu)
  obtain ⟨c', hc'⟩ := hc.exists_left_inv
  obtain ⟨y₁, θ₁, hθ₁, hy₁, hd₁, hov⟩ := henselSolutionOverconvergent K v e p.m p.G p.y₀ c hc
    (fun i => hasSmallCoeffs_of_mem_extendedMaximalIdeal v _ (p.hG i)) hcd ϖ hϖ0 hϖ1
  obtain ⟨r, hr⟩ := exists_aeval_affineSubst_eq_C_add_C_mul y₁ (C ϖ) z
  have hCm : (C ϖ : MvPolynomial (Fin e) v.integer) ∈ extendedMaximalIdeal v v.integer e :=
    Ideal.subset_span ⟨_, hϖ1, rfl⟩
  obtain ⟨H, hH1, hH2⟩ := hov 1 (by simpa using hθ₁)
  have key : ∀ (P : v.integer →+* F) (s : Fin e → F), (∀ r : v.integer, ‖P r‖₊ = v (r : K)) →
      (∀ i, ‖s i‖ ≤ 1) → ∀ w : Fin p.m → F, (∀ i, ‖w i‖ ≤ 1) → (∀ i, eval₂ (evalPoint P s) w (H i) = 0) →
      f (evalPoint P s) = evalPoint P s (aeval y₁ z) + evalPoint P s (C ϖ) * eval₂ (evalPoint P s) w r := by
    intro P s hP hs w hw h0
    have hadm := isAdmissiblePoint_evalPoint v _ le_rfl P hP s hs
    have hsol := isHenselSolution_of_adjugate_mul_eq_C_mul p _ hadm y₁ (C c) (C ϖ) (hc.map C) hCm (fun i => hm (hy₁ i)) (hm hd₁)
      _ hH2 w hw fun i => by
        rw [eval₂_map, evalPoint_comp_scaleVars]
        simp only [map_one, one_mul]
        exact h0 i
    rw [hf _ hadm _ hsol, ← eval₂_aeval_affineSubst, hr, eval₂_add, eval₂_mul, eval₂_C, eval₂_C]
  refine ⟨aeval y₁ z, fun P s hP hs => ?_⟩
  have hadm := isAdmissiblePoint_evalPoint v _ le_rfl P hP s hs
  obtain ⟨w, hw, -⟩ := hB.1 _ F _ (presAtZeroOfNearScalar (extendedMaximalIdeal v v.integer e) H (C c) (C c')
    (by rw [← map_mul, hc', map_one]) fun i d => hm (hH1 i d)) _ hadm
  have hw1 : ∀ i, ‖w i‖ ≤ 1 := fun i => by
    have : ‖w i - evalPoint P s 0‖ < 1 := hw.2 i
    rw [map_zero, sub_zero] at this
    exact this.le
  rw [key P s hP hs w hw1 hw.1, add_sub_cancel_left, norm_mul, evalPoint, eval₂Hom_C]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_eval₂_le_one _ hadm.1 w hw1 r)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianFunctions
