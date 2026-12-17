import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChainDifference
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ValuationAtlas k K v)

variable {j0 jt : 𝒜.ι} {m : ℕ} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y₁ Y₂ : Finset K} {jc₁ jc₂ : 𝒜.ι}
    {Pt₁ : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc₁ →+* F)}
    {Pt₂ : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc₂ →+* F)}
    {Pk₁ Pk₂ : (K →ₐ[k] F) → (Fin m → F) → (K →ₐ[k] F)}
    {U₁ U₂ : K → (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → F}
    {Mk₁ Mk₂ : (Fin m → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}

theorem chainState_norm_sub_lt_one (hS₁ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂)
    (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (S₀ : Fin m → F) (hS₀ : ∀ l, ‖S₀ l‖ ≤ 1)
    (b : 𝒜.R j0) (hiso : ‖Pk₁ P₀ S₀ b - Pk₂ P₀ S₀ b‖ < 1) :
    ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ∀ π ∈ 𝒜.centredPoints F jt, ∀ s : Fin m → F, (∀ l, ‖s l‖₊ ≤ ρ) →
      ∀ h0 : 𝒜.R j0 ≤ 𝒜.R jt,
      ‖Mk₁ s (π.comp (Subring.inclusion h0)) b - Mk₂ s (π.comp (Subring.inclusion h0)) b‖ < 1 := by
  intro ρ hρ π hπ s hs h0
  have hμρ' : ρ * v μ ≤ 1 := (mul_le_mul_of_nonneg_left hμρ ρ.2).trans hρ
  obtain ⟨c₁, hc₁⟩ := exists_isHenselianFunctionWithResidue_apply hS₁.hmap (Subring.inclusion hS₁.h0c b)
  obtain ⟨c₂, hc₂⟩ := exists_isHenselianFunctionWithResidue_apply hS₂.hmap (Subring.inclusion hS₂.h0c b)
  have hh : IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R jt) m) (chainDifference 𝒜 hS₁ hS₂ b) (C c₁ + -C c₂) :=
    isHenselianFunctionWithResidue_congr (isHenselianFunctionWithResidue_add hc₁ (isHenselianFunctionWithResidue_neg hc₂)) (fun _ _ => by simp only [chainDifference, RingHom.id_apply]; ring)
  have hadm0 : IsAdmissiblePoint (extendedMaximalIdeal v (𝒜.R jt) m) (evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * S₀ l) :=
    ExtensionTransfer.isAdmissiblePoint_evalPoint_of_mem_centredPoints 𝒜 (ExtensionTransfer.restrictPoint_mem_centredPoints 𝒜 hP₀ jt) _ fun l => by
      rw [norm_mul]; exact mul_le_one₀ (ExtensionTransfer.norm_restrictPoint_le_one hP₀ _ (𝒜.R_le jt) ⟨μ, hμ⟩) (norm_nonneg _) (hS₀ l)
  have h1 := (norm_sub_lt_one_and_norm_le_one hh _ hadm0).1
  rw [chainDifference_evalPoint_restrictPoint 𝒜 hS₁ hS₂ b P₀ hP₀ S₀ hS₀] at h1
  have h2 : ‖(evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * S₀ l) (C c₁ + -C c₂)‖ < 1 := by
    have := IsUltrametricDist.norm_add_le_max (Pk₁ P₀ S₀ b - Pk₂ P₀ S₀ b)
      (-((Pk₁ P₀ S₀ b - Pk₂ P₀ S₀ b) - (evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * S₀ l) (C c₁ + -C c₂)))
    rw [norm_neg, neg_sub, add_sub_cancel] at this
    exact lt_of_le_of_lt this (max_lt hiso h1)
  have hv : v ((c₁ : K) - (c₂ : K)) < 1 := by
    have : ‖P₀ ((c₁ : K) - (c₂ : K))‖ < 1 := by simpa [evalPoint, restrictPoint, sub_eq_add_neg] using h2
    have h3 := hP₀ ((c₁ : K) - (c₂ : K))
    rw [← h3]; exact_mod_cast this
  have hσ := norm_mul_le_one_of_nnnorm_le 𝒜 hμ (hμn π hπ) hμρ' hs
  have hadm := ExtensionTransfer.isAdmissiblePoint_evalPoint_of_mem_centredPoints 𝒜 hπ _ hσ
  have h4 := (norm_sub_lt_one_and_norm_le_one hh _ hadm).1
  have h5 : ‖(evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂)‖ < 1 := by
    have : (evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂) = π (c₁ - c₂) := by simp [evalPoint, sub_eq_add_neg]
    rw [this]
    exact (hπ.2.1 _).2 (by simpa using hv)
  rw [chainState_sub_eq_chainDifference 𝒜 hS₁ hS₂ b ρ hρ π hπ s hs h0]
  have := IsUltrametricDist.norm_add_le_max
    (chainDifference 𝒜 hS₁ hS₂ b (evalPoint π fun l => π ⟨μ, hμ⟩ * s l) - (evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂))
    ((evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂))
  rw [sub_add_cancel] at this
  exact lt_of_le_of_lt this (max_lt h4 h5)

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
