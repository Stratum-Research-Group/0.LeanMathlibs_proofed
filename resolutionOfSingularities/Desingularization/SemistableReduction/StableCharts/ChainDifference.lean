import Desingularization.SemistableReduction.StableCharts.HomogenizedRelationSolutions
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

def chainDiff (hS₁ : LetterChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : LetterChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (b : 𝒜.R j0)
    (π : MvPolynomial (Fin m) (𝒜.R jt) →+* F) : F :=
  Pt₁ π (Subring.inclusion hS₁.h0c b) - Pt₂ π (Subring.inclusion hS₂.h0c b)

theorem chainDiff_isHenselianFunction (hS₁ : LetterChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : LetterChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (b : 𝒜.R j0) :
    Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (chainDiff 𝒜 hS₁ hS₂ b) := by
  obtain ⟨a₁, h₁⟩ := isHenselianFunction_apply_of_isHenselianMap hS₁.hmap (Subring.inclusion hS₁.h0c b)
  obtain ⟨a₂, h₂⟩ := isHenselianFunction_apply_of_isHenselianMap hS₂.hmap (Subring.inclusion hS₂.h0c b)
  exact ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add h₁ (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_neg h₂)) fun _ _ => by simp only [chainDiff]; ring⟩

theorem chainDiff_restrictPoint_eq_sub (hS₁ : LetterChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : LetterChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (b : 𝒜.R j0)
    (P : K →ₐ[k] F) (hP : IsPointOverValuation v P) (s : Fin m → F) (hs : ∀ l, ‖s l‖ ≤ 1) :
    chainDiff 𝒜 hS₁ hS₂ b (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l) = Pk₁ P s b - Pk₂ P s b := by
  simp only [chainDiff]
  rw [(hS₁.iso P s hP hs).2, (hS₂.iso P s hP hs).2]
  rfl

theorem chainMap_sub_eq_chainDiff_evalPoint (hS₁ : LetterChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : LetterChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (b : 𝒜.R j0)
    (ρ : ℝ≥0) (hρ : ρ * rm ≤ 1) (π : 𝒜.R jt →+* F) (hπ : π ∈ 𝒜.centredPoints F jt) (s : Fin m → F)
    (hs : ∀ l, ‖s l‖₊ ≤ ρ) (h0 : 𝒜.R j0 ≤ 𝒜.R jt) :
    Mk₁ s (π.comp (Subring.inclusion h0)) b - Mk₂ s (π.comp (Subring.inclusion h0)) b =
      chainDiff 𝒜 hS₁ hS₂ b (Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) := by
  have e1 : π.comp (Subring.inclusion h0) = π.comp (Subring.inclusion hS₁.h0t) := rfl
  rw [e1, hS₁.real ρ hρ π hπ s hs]
  have e2 : π.comp (Subring.inclusion hS₁.h0t) = π.comp (Subring.inclusion hS₂.h0t) := rfl
  rw [e2, hS₂.real ρ hρ π hπ s hs]
  rfl

theorem chainMap_eq_of_eq_at_gaussPoint (hS₁ : LetterChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : LetterChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂)
    (hμ0 : μ ≠ 0) (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (P₀ : K →ₐ[k] F) (hP₀ : IsPointOverValuation v P₀) (s₀ : Fin m → F) (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) s₀)
    (hid : Pk₁ P₀ s₀ = Pk₂ P₀ s₀) :
    ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ∀ π ∈ 𝒜.centredPoints F jt, ∀ s : Fin m → F, (∀ l, ‖s l‖₊ ≤ ρ) →
      ∀ h0 : 𝒜.R j0 ≤ 𝒜.R jt, Mk₁ s (π.comp (Subring.inclusion h0)) = Mk₂ s (π.comp (Subring.inclusion h0)) := by
  intro ρ hρ π hπ s hs h0
  have hμρ' : ρ * v μ ≤ 1 := (mul_le_mul_of_nonneg_left hμρ ρ.2).trans hρ
  ext b
  rw [← sub_eq_zero, chainMap_sub_eq_chainDiff_evalPoint 𝒜 hS₁ hS₂ b ρ hρ π hπ s hs h0]
  obtain ⟨had0, hinj⟩ := HenselianExtensionMap.isAdmissible_and_injective_evalPoint_of_isGaussPoint 𝒜 hP₀ hs₀ jt ⟨μ, hμ⟩ hμ0
  have hadm := HenselianExtensionMap.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ (norm_mul_le_one_of_mul_valuation_le_one 𝒜 hμ (hμn π hπ) hμρ' hs)
  have key := isHenselianFunction_eq_of_eq_at_injective v (𝒜.R jt) (𝒜.R_le jt) (𝒜.normal jt) (chainDiff_isHenselianFunction 𝒜 hS₁ hS₂ b)
    (f := chainDiff 𝒜 hS₁ hS₂ b) (g := fun _ => 0) ⟨0, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply 0 |> fun h => Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr h fun _ _ => by simp⟩ _ had0 hinj
    (by rw [chainDiff_restrictPoint_eq_sub 𝒜 hS₁ hS₂ b P₀ hP₀ s₀ hs₀.1, hid, sub_self]) _ hadm
  exact key

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
