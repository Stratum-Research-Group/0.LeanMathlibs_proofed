import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTuplePermutation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem isClose_symm {L : IntermediateField k Ω} {P Q : L →ₐ[k] Ω} (h : IsClose P Q) : IsClose Q P :=
  Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.IsNear.symm h

theorem exists_close_of_isClose_comp_baseInclusion (hG : IsGaussTuple (normValuation Ω) K.val a 1) {χ₁ χ₂ : adjoinParams K a →ₐ[k] Ω} (h1 : IsIsometric χ₁)
    (ha : ∀ i, χ₁ ⟨a i, mem_adjoinParams K a i⟩ = χ₂ ⟨a i, mem_adjoinParams K a i⟩)
    (hN : IsClose (χ₁.comp (baseInclusion K a)) (χ₂.comp (baseInclusion K a))) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖χ₂ x - χ₁ x‖ ≤ θ * ‖(x : Ω)‖ := by
  obtain ⟨θ, hθ, hf⟩ := hN
  refine ⟨θ, hθ, fun x => ?_⟩
  have := norm_algHom_sub_le_of_isGaussTuple (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) le_rfl hG h1 hθ (fun x => hf x) ha x
  rwa [h1] at this

theorem norm_sub_le_on_henselization (L : IntermediateField k Ω) (J₁ J₂ : Ω →ₐ[k] Ω) (h1 : ∀ z, ‖J₁ z‖ = ‖z‖)
    (h2 : ∀ z, ‖J₂ z‖ = ‖z‖) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1)
    (h : ∀ f ∈ L, ‖J₂ f - J₁ f‖ ≤ θ * ‖f‖) : ∀ z ∈ henselization (normValuation Ω) L, ‖J₂ z - J₁ z‖ ≤ θ * ‖z‖ := by
  intro z hz
  by_cases hz0 : z = 0
  · simp [hz0]
  have hpos : 0 < θ * ‖z‖ := mul_pos hθ0 (norm_pos_iff.2 hz0)
  obtain ⟨c, hc, hc'⟩ := hz.2 ⟨θ * ‖z‖, hpos.le⟩ (by exact_mod_cast hpos)
  have hzc : ‖z - c‖ < θ * ‖z‖ := by
    have : ‖z - c‖₊ < ⟨θ * ‖z‖, hpos.le⟩ := hc'
    exact_mod_cast this
  have hlt : ‖c - z‖ < ‖z‖ := by
    rw [norm_sub_rev]; exact hzc.trans (mul_lt_of_lt_one_left (norm_pos_iff.2 hz0) hθ)
  have hcz : ‖c‖ = ‖z‖ := norm_eq_of_norm_sub_lt hlt
  have e : J₂ z - J₁ z = (J₂ (z - c) - J₁ (z - c)) + (J₂ c - J₁ c) := by
    rw [map_sub, map_sub]; ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg, h1, h2, max_self]; exact hzc.le
  · rw [← hcz]; exact h c hc

theorem aut_symm_mem_henselization (Φ : ParameterFamily K a) {z : Ω} (hz : z ∈ henselization (normValuation Ω) (adjoinParams K a)) :
    Φ.g.symm z ∈ henselization (normValuation Ω) (adjoinParams K a) := by
  rw [← Φ.hens_eq] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rwa [AlgEquiv.symm_apply_apply]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
