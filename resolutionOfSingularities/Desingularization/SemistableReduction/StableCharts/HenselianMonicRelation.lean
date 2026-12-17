import Desingularization.SemistableReduction.StableCharts.ChainDifferenceIntegralSolutions
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
open Desingularization.HenselianFunctions.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

theorem eval₂_restrictPoint_map_inclusion (P : K →ₐ[k] F) {R : Subring K} (hR : R ≤ v.integer) {M M' : ℕ}
    (LoA : MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (z : Fin M → F) (z' : Fin M' → F) :
    eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) z' (MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) LoA) =
      eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) z) z' LoA := by
  rw [eval₂_map]
  congr 1
  rw [Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_map, restrictPoint_comp_inclusion]

variable (𝒜 : Atlas k K v)
variable {M M' : ℕ} {j0 jt : 𝒜.ι} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y₁ Y₂ : Finset K} {jc₁ jc₂ : 𝒜.ι}
    {Pt₁ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₁ →+* F)}
    {Pt₂ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₂ →+* F)}
    {Pk₁ Pk₂ : (K →ₐ[k] F) → (Fin (M + M') → F) → (K →ₐ[k] F)}
    {U₁ U₂ : K → (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → F}
    {Mk₁ Mk₂ : (Fin (M + M') → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}

theorem exists_henselian_monic_relation_of_letterChainState (hS₁ : LetterChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : LetterChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (hμ0 : μ ≠ 0)
    (P₀ : K →ₐ[k] F) (hP₀ : IsPointOverValuation v P₀) (z₀ : Fin M → F) (hz₀ : ∀ l, ‖z₀ l‖ ≤ 1) {q : ℕ} (hq : 0 < q)
    (LoA : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R jt)))
    (LoV : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) v.integer))
    (hLo : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le jt))) (LoA l) = LoV l)
    (hdeg : ∀ l, ∀ d ∈ (LoA l).support, d.degree < q)
    (hdegV : ∀ l, ∀ d ∈ (LoV l).support, d.degree < q)
    (hd : ∀ l, ∀ d ∈ (LoA l).support, ∀ a ∈ ((LoA l).coeff d).support, a.degree + d.degree ≤ q)
    (b : 𝒜.R j0) (θb : ℝ≥0)
    (hiso : ∀ z' : Fin M' → F, (∀ l, z' l ^ q + eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) z₀) z' (LoV l) = 0) →
      ‖Pk₁ P₀ (Fin.append z₀ z') b - Pk₂ P₀ (Fin.append z₀ z') b‖₊ ≤ θb) :
    ∃ (N : ℕ) (c : Fin N → (MvPolynomial (Fin M) v.integer →+* F) → F), (∀ j, Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer M) (c j)) ∧
      (∀ j : Fin N, ‖c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) z₀)‖₊ ≤ θb ^ (N - j)) ∧
      ∀ P : K →ₐ[k] F, IsPointOverValuation v P → ∀ z : Fin M → F, (∀ l, ‖z l‖ ≤ 1) → ∀ z' : Fin M' → F,
        (∀ l, z' l ^ q + eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) z' (LoV l) = 0) →
        (Pk₁ P (Fin.append z z') b - Pk₂ P (Fin.append z z') b) ^ N +
          ∑ j : Fin N, c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) *
            (Pk₁ P (Fin.append z z') b - Pk₂ P (Fin.append z z') b) ^ (j : ℕ) = 0 := by
  obtain ⟨N, c, hc, hroot⟩ := exists_henselian_monic_poly_roots_iff_solution (F := F) (𝒜.R jt) (𝒜.R_le jt) ⟨μ, hμ⟩ hq LoA hdeg _ (chainDiff_isHenselianFunction 𝒜 hS₁ hS₂ b)
  set μV : v.integer := ⟨μ, 𝒜.R_le jt hμ⟩
  have hval : ∀ (P : K →ₐ[k] F) (z : Fin M → F) (j : Fin N),
      c j ((Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z).comp (mapToIntegerScaled (𝒜.R_le jt) μV)) =
        c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * z l) := by
    intro P z j; rw [evalPoint_comp_mapToIntegerScaled, restrictPoint_comp_inclusion]; rfl
  have hadmP : ∀ P : K →ₐ[k] F, IsPointOverValuation v P → ∀ z : Fin M → F, (∀ l, ‖z l‖ ≤ 1) →
      Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) M) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * z l) := fun P hP z hz =>
    HenselianExtensionMap.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (HenselianExtensionMap.restrictPoint_mem_centredPoints 𝒜 hP jt) _ fun l => by
      rw [norm_mul]; exact mul_le_one₀ (HenselianExtensionMap.norm_restrictPoint_le_one hP _ (𝒜.R_le jt) ⟨μ, hμ⟩) (norm_nonneg _) (hz l)
  have hsolV : ∀ (P : K →ₐ[k] F) (z : Fin M → F) (z' : Fin M' → F),
      (∀ l, z' l ^ q + eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) z' (LoV l) = 0) ↔
        ∀ l, z' l ^ q + eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) z) z' (LoA l) = 0 := by
    intro P z z'
    simp only [← hLo, eval₂_restrictPoint_map_inclusion P (𝒜.R_le jt)]
  refine ⟨N, fun j ω => c j (ω.comp (mapToIntegerScaled (𝒜.R_le jt) μV)),
    fun j => isHenselianFunction_comp_of_isHenselianMap (isHenselianMap_comp_mapToIntegerScaled (𝒜.R_le jt) μV) (hc j), fun j => ?_, ?_⟩
  · beta_reduce
    rw [hval]
    refine (nnnorm_roots_le_iff_nnnorm_coeff_le N (fun i => c i (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * z₀ l)) θb).1 ?_ j
    intro w hw
    obtain ⟨σ', hrel, rfl⟩ := (hroot _ _ (hadmP P₀ hP₀ z₀ hz₀) w).1 hw
    obtain ⟨z', rfl, hsol⟩ := exists_solution_of_homogenized_relation (F := F) ⟨μ, hμ⟩ LoA hd (restrictPoint P₀ (𝒜.R jt)) (apply_ne_zero_of_isPointOverValuation hP₀ hμ0) z₀ σ' hrel
    have hle := nnnorm_solution_le_one_of_degree_lt P₀ hP₀ (𝒜.R_le jt) LoA hdeg z₀ hz₀ z' hsol
    have hap : ∀ l, ‖Fin.append z₀ z' l‖ ≤ 1 := fun l => by
      have := nnnorm_finAppend_le z₀ z' 1 (fun l => by have := hz₀ l; exact_mod_cast this) hle l
      exact_mod_cast this
    have e1 := chainDiff_restrictPoint_eq_sub 𝒜 hS₁ hS₂ b P₀ hP₀ _ hap
    rw [← finAppend_const_mul] at e1
    rw [show (restrictPoint P₀ (𝒜.R jt)) ⟨μ, hμ⟩ = P₀ μ from rfl, e1]
    exact hiso z' ((hsolV P₀ z₀ z').2 hsol)
  · intro P hP z hz z' hz'
    have hsol := (hsolV P z z').1 hz'
    have hle := nnnorm_solution_le_one_of_degree_lt P hP le_rfl LoV hdegV z hz z' hz'
    have hap : ∀ l, ‖Fin.append z z' l‖ ≤ 1 := fun l => by
      have := nnnorm_finAppend_le z z' 1 (fun l => by have := hz l; exact_mod_cast this) hle l
      exact_mod_cast this
    have hr := (hroot _ _ (hadmP P hP z hz) _).2 ⟨_, eval₂Hom_pow_add_homogenize_eq_zero ⟨μ, hμ⟩ LoA hd (restrictPoint P (𝒜.R jt)) z z' hsol, rfl⟩
    have e1 := chainDiff_restrictPoint_eq_sub 𝒜 hS₁ hS₂ b P hP _ hap
    rw [← finAppend_const_mul] at e1
    simp only [show (restrictPoint P (𝒜.R jt)) ⟨μ, hμ⟩ = P μ from rfl, e1] at hr
    simpa only [hval] using hr

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
