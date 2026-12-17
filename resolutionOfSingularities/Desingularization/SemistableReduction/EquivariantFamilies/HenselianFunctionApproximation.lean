import Desingularization.HenselianFunctions.OverconvergentEvaluation
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction
open Desingularization.HenselianFunctions Desingularization.HenselianFunctions.HenselLemma Desingularization.HenselianFunctions.Overconvergence

variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)
  {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem exists_norm_sub_evalPoint_le_of_isHenselianFunction (hB : Desingularization.HenselianFunctions.HenselianFunctionClosureProperties.{u}) {e : ℕ} (f : (MvPolynomial (Fin e) v.integer →+* F) → F)
    (hf : Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) f) (ϖ : v.integer) (hϖ0 : ϖ ≠ 0) (hϖ1 : v (ϖ : K) < 1) :
    ∃ q : MvPolynomial (Fin e) v.integer, ∀ (P : v.integer →+* F) (s : Fin e → F),
      (∀ r : v.integer, ‖P r‖₊ = v (r : K)) → (∀ i, ‖s i‖ ≤ 1) → ‖f (Desingularization.HenselianFunctions.evalPoint P s) - Desingularization.HenselianFunctions.evalPoint P s q‖ ≤ ‖P ϖ‖ := by
  obtain ⟨a₀, p, z, _, hf⟩ := hf
  classical
  have hm : ∀ {q : MvPolynomial (Fin e) v.integer}, Desingularization.HenselianFunctions.HasSmallCoeffs v q → q ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e :=
    fun h => Desingularization.HenselianFunctions.Overconvergence.mem_maximalIdealMvPolynomial_of_coeff v _ _ h
  obtain ⟨u, hu⟩ := p.hJ
  obtain ⟨c, hc, hcd⟩ := Desingularization.HenselianFunctions.Overconvergence.exists_isUnit_hasSmallCoeffs_sub_C v _ _ (Desingularization.HenselianFunctions.Overconvergence.hasSmallCoeffs_of_mem_maximalIdealMvPolynomial v _ hu)
  obtain ⟨c', hc'⟩ := hc.exists_left_inv
  obtain ⟨y₁, θ₁, hθ₁, hy₁, hd₁, hov⟩ := Desingularization.HenselianFunctions.henselSolutionOverconvergent K v e p.m p.G p.y₀ c hc
    (fun i => Desingularization.HenselianFunctions.Overconvergence.hasSmallCoeffs_of_mem_maximalIdealMvPolynomial v _ (p.hG i)) hcd ϖ hϖ0 hϖ1
  obtain ⟨r, hr⟩ := Desingularization.HenselianFunctions.Overconvergence.exists_aeval_add_mul_X_eq_C_add y₁ (C ϖ) z
  have hCm : (C ϖ : MvPolynomial (Fin e) v.integer) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e :=
    Ideal.subset_span ⟨_, hϖ1, rfl⟩
  obtain ⟨H, hH1, hH2⟩ := hov 1 (by simpa using hθ₁)
  have key : ∀ (P : v.integer →+* F) (s : Fin e → F), (∀ r : v.integer, ‖P r‖₊ = v (r : K)) →
      (∀ i, ‖s i‖ ≤ 1) → ∀ w : Fin p.m → F, (∀ i, ‖w i‖ ≤ 1) → (∀ i, eval₂ (Desingularization.HenselianFunctions.evalPoint P s) w (H i) = 0) →
      f (Desingularization.HenselianFunctions.evalPoint P s) = Desingularization.HenselianFunctions.evalPoint P s (aeval y₁ z) + Desingularization.HenselianFunctions.evalPoint P s (C ϖ) * eval₂ (Desingularization.HenselianFunctions.evalPoint P s) w r := by
    intro P s hP hs w hw h0
    have hadm := Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint v _ le_rfl P hP s hs
    have hsol := Desingularization.HenselianFunctions.Overconvergence.isHenselSolution_add_mul_of_adjugate p _ hadm y₁ (C c) (C ϖ) (hc.map C) hCm (fun i => hm (hy₁ i)) (hm hd₁)
      _ hH2 w hw fun i => by
        rw [eval₂_map, Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_scaleVars]
        simp only [map_one, one_mul]
        exact h0 i
    rw [hf _ hadm _ hsol, ← Desingularization.HenselianFunctions.Overconvergence.eval₂_aeval_add_mul_X, hr, eval₂_add, eval₂_mul, eval₂_C, eval₂_C]
  refine ⟨aeval y₁ z, fun P s hP hs => ?_⟩
  have hadm := Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint v _ le_rfl P hP s hs
  obtain ⟨w, hw, -⟩ := hB.1 _ F _ (Desingularization.HenselianFunctions.Overconvergence.presOfNearDiagonal (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) H (C c) (C c')
    (by rw [← map_mul, hc', map_one]) fun i d => hm (hH1 i d)) _ hadm
  have hw1 : ∀ i, ‖w i‖ ≤ 1 := fun i => by
    have : ‖w i - Desingularization.HenselianFunctions.evalPoint P s 0‖ < 1 := hw.2 i
    rw [map_zero, sub_zero] at this
    exact this.le
  rw [key P s hP hs w hw1 hw.1, add_sub_cancel_left, norm_mul, Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]
  exact mul_le_of_le_one_right (norm_nonneg _) (Desingularization.HenselianFunctions.Overconvergence.norm_eval₂_le_one _ hadm.1 w hw1 r)

end Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction
