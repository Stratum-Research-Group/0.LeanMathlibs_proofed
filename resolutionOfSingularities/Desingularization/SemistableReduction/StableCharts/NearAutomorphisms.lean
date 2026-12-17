import Desingularization.SemistableReduction.StableCharts.GaussTuplePermutation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.ActionExtension Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem isNear_symm {L : IntermediateField k Ω} {P Q : L →ₐ[k] Ω} (h : IsNear P Q) : IsNear Q P :=
  Desingularization.AbsorbingWords.IsNear.symm h

theorem exists_norm_sub_le_of_isNear (hG : IsGaussTuple (normValuation Ω) K.val a 1) {χ₁ χ₂ : adjoinTuple K a →ₐ[k] Ω} (h1 : IsIsometric χ₁)
    (ha : ∀ i, χ₁ ⟨a i, apply_mem_adjoinTuple K a i⟩ = χ₂ ⟨a i, apply_mem_adjoinTuple K a i⟩)
    (hN : IsNear (χ₁.comp (inclusionAdjoin K a)) (χ₂.comp (inclusionAdjoin K a))) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖χ₂ x - χ₁ x‖ ≤ θ * ‖(x : Ω)‖ := by
  obtain ⟨θ, hθ, hf⟩ := hN
  refine ⟨θ, hθ, fun x => ?_⟩
  have := norm_sub_le_mul_of_isGaussTuple_of_eq_on_tuple (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) le_rfl hG h1 hθ (fun x => hf x) ha x
  rwa [h1] at this

theorem norm_sub_le_on_henselization (L : IntermediateField k Ω) (J₁ J₂ : Ω →ₐ[k] Ω) (h1 : ∀ z, ‖J₁ z‖ = ‖z‖)
    (h2 : ∀ z, ‖J₂ z‖ = ‖z‖) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1)
    (h : ∀ f ∈ L, ‖J₂ f - J₁ f‖ ≤ θ * ‖f‖) : ∀ z ∈ Desingularization.henselization (normValuation Ω) L, ‖J₂ z - J₁ z‖ ≤ θ * ‖z‖ := by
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

theorem toAlgEquiv_symm_mem_henselization (Φ : IsometricFamily K a) {z : Ω} (hz : z ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a)) :
    Φ.g.symm z ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := by
  rw [← Φ.hens_eq] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rwa [AlgEquiv.symm_apply_apply]

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
