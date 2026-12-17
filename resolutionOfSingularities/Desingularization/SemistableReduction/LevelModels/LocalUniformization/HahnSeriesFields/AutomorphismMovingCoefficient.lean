import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CoefficientMovingAutomorphism
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SupportBoundReductions
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u v

theorem existsAutMovingCoeffTwoGrounds_of_extendsNearIdentity (hExtendsNearIdentityEmbedding : ExtendsNearIdentityEmbedding.{v}) : ExistsAutMovingCoeffTwoGrounds.{u, v} := by
  intro k₀ k κ _ _ _ _ _ _ _ hT A _ b b' γ hγ _ hb'
  have : IsAlgClosed (RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  have : IsAlgClosed (RealHahnSeriesField A) := hahnField_isAlgClosed A
  let φ : RealHahnSeriesField A →+* RealHahnSeriesField κ := RealHahnSeriesField.map (algebraMap A κ)
  have h : ∀ c, ‖b' - b‖ < ‖b - φ c‖ := fun c => by
    refine (RealHahnSeriesField.norm_lt_exp_iff.2 fun δ hδ => ?_).trans_le
      (RealHahnSeriesField.exp_le_norm_of_coeff_ne_zero (γ := γ) fun h0 => hγ ?_)
    · rw [RealHahnSeriesField.coeff_sub, hb' δ hδ, sub_self]
    · rw [RealHahnSeriesField.coeff_sub, sub_eq_zero] at h0
      rw [h0]
      exact (c.coeff γ).2
  obtain ⟨L, σ, hσ, ⟨hb, hσb⟩, hc⟩ := SphericallyComplete.exists_subfield_ringHom_close_to_id φ h
  obtain ⟨ρ, hρ, hρσ⟩ := hExtendsNearIdentityEmbedding (RealHahnSeriesField κ) (hahnField_sphericallyComplete κ) L σ hσ
  have hfix : ∀ c : RealHahnSeriesField κ, (∀ δ, c.coeff δ ∈ A) → ρ c = c := by
    intro c hcA
    let c' : RealHahnSeriesField A := RealHahnSeriesField.mk (fun δ => ⟨c.coeff δ, hcA δ⟩)
      (c.isWF_support.mono fun δ hδ h0 => hδ (Subtype.ext h0))
    have e : φ c' = c := RealHahnSeriesField.ext fun _ => rfl
    obtain ⟨h1, h2⟩ := hc c'
    rw [← e]
    exact (hρσ ⟨_, h1⟩).trans h2
  refine ⟨AlgEquiv.ofRingEquiv (f := ρ) fun a => hfix _ fun δ => ?_, hρ,
    (hρσ ⟨b, hb⟩).trans hσb, hfix⟩
  obtain ⟨c, hc⟩ := hT.coef a δ
  rw [← hc]
  exact A.algebraMap_mem c

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
