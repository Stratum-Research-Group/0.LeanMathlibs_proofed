import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChainStateNormBound
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ValuationAtlas k K v)

variable {M M' : ℕ} {j0 jt : 𝒜.ι} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y₁ Y₂ : Finset K} {jc₁ jc₂ : 𝒜.ι}
    {Pt₁ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₁ →+* F)}
    {Pt₂ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₂ →+* F)}
    {Pk₁ Pk₂ : (K →ₐ[k] F) → (Fin (M + M') → F) → (K →ₐ[k] F)}
    {U₁ U₂ : K → (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → F}
    {Mk₁ Mk₂ : (Fin (M + M') → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}

theorem nnnorm_le_one_of_monic_equations (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) {R : Subring K} (hR : R ≤ v.integer) {q : ℕ}
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) (hdeg : ∀ l, ∀ d ∈ (Lo l).support, d.degree < q)
    (z₀ : Fin M → F) (hz₀ : ∀ l, ‖z₀ l‖ ≤ 1) (z' : Fin M' → F)
    (h : ∀ l, z' l ^ q + eval₂ (evalPoint (restrictPoint P₀ R) z₀) z' (Lo l) = 0) : ∀ l, ‖z' l‖₊ ≤ 1 :=
  nnnorm_le_one_of_pow_add_eval_eq_zero (evalPoint (restrictPoint P₀ R) z₀) (fun c => by
    have hc := HenselSolutions.norm_eval₂_le_one (restrictPoint P₀ R) (ExtensionTransfer.norm_restrictPoint_le_one hP₀ _ hR) z₀ hz₀ c
    exact_mod_cast hc) Lo hdeg z' h

theorem chainState_norm_sub_lt_one_of_monic_equations (hS₁ : ChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (hμ0 : μ ≠ 0)
    (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (z₀ : Fin M → F) (hz₀ : ∀ l, ‖z₀ l‖ ≤ 1) {q : ℕ} (hq : 0 < q)
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R jt)))
    (hdeg : ∀ l, ∀ d ∈ (Lo l).support, d.degree < q)
    (hd : ∀ l, ∀ d ∈ (Lo l).support, ∀ a ∈ ((Lo l).coeff d).support, a.degree + d.degree ≤ q)
    (b : 𝒜.R j0)
    (hiso : ∀ z' : Fin M' → F, (∀ l, z' l ^ q + eval₂ (evalPoint (restrictPoint P₀ (𝒜.R jt)) z₀) z' (Lo l) = 0) →
      (∀ l, ‖z' l‖₊ ≤ 1) → ‖Pk₁ P₀ (Fin.append z₀ z') b - Pk₂ P₀ (Fin.append z₀ z') b‖ < 1) :
    ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ∀ π ∈ 𝒜.centredPoints F jt, ∀ (z : Fin M → F) (z' : Fin M' → F), (∀ l, ‖z l‖₊ ≤ ρ) →
      (∀ l, ‖z' l‖₊ ≤ ρ) → (∀ l, z' l ^ q + eval₂ (evalPoint π z) z' (Lo l) = 0) → ∀ h0 : 𝒜.R j0 ≤ 𝒜.R jt,
      ‖Mk₁ (Fin.append z z') (π.comp (Subring.inclusion h0)) b -
        Mk₂ (Fin.append z z') (π.comp (Subring.inclusion h0)) b‖ < 1 := by
  intro ρ hρ π hπ z z' hz hz' hrel h0
  have hμρ' : ρ * v μ ≤ 1 := (mul_le_mul_of_nonneg_left hμρ ρ.2).trans hρ
  obtain ⟨N, c, hc, hroot⟩ := exists_henselian_coeffs_root_iff_solution (F := F) (𝒜.R jt) (𝒜.R_le jt) ⟨μ, hμ⟩ hq Lo hdeg _ (isHenselianFunction_chainDifference 𝒜 hS₁ hS₂ b)
  have hadm := ExtensionTransfer.isAdmissiblePoint_evalPoint_of_mem_centredPoints 𝒜 hπ _ (norm_mul_le_one_of_nnnorm_le 𝒜 hμ (hμn π hπ) hμρ' hz)
  have hzr := (hroot π _ hadm _).2 ⟨_, eval₂Hom_relation_eq_zero_of_solution ⟨μ, hμ⟩ Lo hd π z z' hrel, rfl⟩
  by_cases hN : N = 0
  · subst hN; simp at hzr
  have hσ₀ : ∀ l, ‖P₀ μ * z₀ l‖ ≤ 1 := fun l => by
    rw [norm_mul]; exact mul_le_one₀ (ExtensionTransfer.norm_restrictPoint_le_one hP₀ _ (𝒜.R_le jt) ⟨μ, hμ⟩) (norm_nonneg _) (hz₀ l)
  have hadm0 : IsAdmissiblePoint (extendedMaximalIdeal v (𝒜.R jt) M) (evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * z₀ l) :=
    ExtensionTransfer.isAdmissiblePoint_evalPoint_of_mem_centredPoints 𝒜 (ExtensionTransfer.restrictPoint_mem_centredPoints 𝒜 hP₀ jt) _ hσ₀
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root
    (monicOfCoeffs N fun i => c i (evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * z₀ l)) (by
      rw [Polynomial.degree_eq_natDegree (monicOfCoeffs_monic _ _).ne_zero, monicOfCoeffs_natDegree]
      exact_mod_cast hN)
  rw [monicOfCoeffs_isRoot_iff] at hw₀
  obtain ⟨σ'₀, hrel₀, -⟩ := (hroot _ _ hadm0 w₀).1 hw₀
  obtain ⟨z'₀, -, hsol⟩ := exists_solution_of_scaled_relation (F := F) ⟨μ, hμ⟩ Lo hd (restrictPoint P₀ (𝒜.R jt)) (isIsometricPoint_apply_ne_zero hP₀ hμ0) z₀ σ'₀ hrel₀
  have hle := nnnorm_le_one_of_monic_equations P₀ hP₀ (𝒜.R_le jt) Lo hdeg z₀ hz₀ z'₀ hsol
  refine chainState_norm_sub_lt_one 𝒜 hS₁ hS₂ hμn hμρ P₀ hP₀ (Fin.append z₀ z'₀) (fun l => ?_) b (hiso z'₀ hsol hle)
    ρ hρ π hπ _ (nnnorm_finAppend_le z z' ρ hz hz') h0
  have ha := nnnorm_finAppend_le z₀ z'₀ 1 (fun l => by have h1 := hz₀ l; exact_mod_cast h1) hle l
  exact_mod_cast ha

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
