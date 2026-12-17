import Desingularization.SemistableReduction.StableCharts.ChainDifference
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
open Desingularization.HenselianFunctions.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : Atlas k K v)

variable {j0 jt : 𝒜.ι} {m : ℕ} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y₁ Y₂ : Finset K} {jc₁ jc₂ : 𝒜.ι}
    {Pt₁ : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc₁ →+* F)}
    {Pt₂ : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc₂ →+* F)}
    {Pk₁ Pk₂ : (K →ₐ[k] F) → (Fin m → F) → (K →ₐ[k] F)}
    {U₁ U₂ : K → (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → F}
    {Mk₁ Mk₂ : (Fin m → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}

theorem norm_chain_sub_lt_one_of_norm_sub_lt_one (hS₁ : LetterChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : LetterChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂)
    (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (P₀ : K →ₐ[k] F) (hP₀ : IsPointOverValuation v P₀) (S₀ : Fin m → F) (hS₀ : ∀ l, ‖S₀ l‖ ≤ 1)
    (b : 𝒜.R j0) (hiso : ‖Pk₁ P₀ S₀ b - Pk₂ P₀ S₀ b‖ < 1) :
    ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ∀ π ∈ 𝒜.centredPoints F jt, ∀ s : Fin m → F, (∀ l, ‖s l‖₊ ≤ ρ) →
      ∀ h0 : 𝒜.R j0 ≤ 𝒜.R jt,
      ‖Mk₁ s (π.comp (Subring.inclusion h0)) b - Mk₂ s (π.comp (Subring.inclusion h0)) b‖ < 1 := by
  intro ρ hρ π hπ s hs h0
  have hμρ' : ρ * v μ ≤ 1 := (mul_le_mul_of_nonneg_left hμρ ρ.2).trans hρ
  obtain ⟨c₁, hc₁⟩ := exists_isHenselianFunctionWithResidue_apply_const hS₁.hmap (Subring.inclusion hS₁.h0c b)
  obtain ⟨c₂, hc₂⟩ := exists_isHenselianFunctionWithResidue_apply_const hS₂.hmap (Subring.inclusion hS₂.h0c b)
  have hh : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (chainDiff 𝒜 hS₁ hS₂ b) (C c₁ + -C c₂) :=
    Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add hc₁ (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_neg hc₂)) (fun _ _ => by simp only [chainDiff, RingHom.id_apply]; ring)
  have hadm0 : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * S₀ l) :=
    HenselianExtensionMap.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (HenselianExtensionMap.restrictPoint_mem_centredPoints 𝒜 hP₀ jt) _ fun l => by
      rw [norm_mul]; exact mul_le_one₀ (HenselianExtensionMap.norm_restrictPoint_le_one hP₀ _ (𝒜.R_le jt) ⟨μ, hμ⟩) (norm_nonneg _) (hS₀ l)
  have h1 := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hh _ hadm0).1
  rw [chainDiff_restrictPoint_eq_sub 𝒜 hS₁ hS₂ b P₀ hP₀ S₀ hS₀] at h1
  have h2 : ‖(Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * S₀ l) (C c₁ + -C c₂)‖ < 1 := by
    have := IsUltrametricDist.norm_add_le_max (Pk₁ P₀ S₀ b - Pk₂ P₀ S₀ b)
      (-((Pk₁ P₀ S₀ b - Pk₂ P₀ S₀ b) - (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * S₀ l) (C c₁ + -C c₂)))
    rw [norm_neg, neg_sub, add_sub_cancel] at this
    exact lt_of_le_of_lt this (max_lt hiso h1)
  have hv : v ((c₁ : K) - (c₂ : K)) < 1 := by
    have : ‖P₀ ((c₁ : K) - (c₂ : K))‖ < 1 := by simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint, sub_eq_add_neg] using h2
    have h3 := hP₀ ((c₁ : K) - (c₂ : K))
    rw [← h3]; exact_mod_cast this
  have hσ := norm_mul_le_one_of_mul_valuation_le_one 𝒜 hμ (hμn π hπ) hμρ' hs
  have hadm := HenselianExtensionMap.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ hσ
  have h4 := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hh _ hadm).1
  have h5 : ‖(Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂)‖ < 1 := by
    have : (Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂) = π (c₁ - c₂) := by simp [Desingularization.HenselianFunctions.evalPoint, sub_eq_add_neg]
    rw [this]
    exact (hπ.2.1 _).2 (by simpa using hv)
  rw [chainMap_sub_eq_chainDiff_evalPoint 𝒜 hS₁ hS₂ b ρ hρ π hπ s hs h0]
  have := IsUltrametricDist.norm_add_le_max
    (chainDiff 𝒜 hS₁ hS₂ b (Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) - (Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂))
    ((Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂))
  rw [sub_add_cancel] at this
  exact lt_of_le_of_lt this (max_lt h4 h5)

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
