import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EventuallyOnCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace EventuallyOnCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {p : ℕ} {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e}
  {C₁ : ValuationChart (normValuation Ω) K}

theorem isClose_symm {P Q : K →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) (hQ : PreservesValuation (normValuation Ω) Q) (h : IsClose P Q) : IsClose Q P := by
  obtain ⟨θ, hθ, hf⟩ := h
  refine ⟨θ, hθ, fun f => ?_⟩
  have h1 : ‖P f‖ = ‖Q f‖ := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) ((hP f).trans (hQ f).symm)
    simpa using this
  rw [norm_sub_rev, ← h1]
  exact hf f

theorem preservesValuation_act (hT : ThetaPushProperties k Ω p K a FF Θ Θi) {P : K →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin e → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) : PreservesValuation (normValuation Ω) (Θ.act P s) := by
  intro f
  by_cases hf : f = 0
  · subst hf
    simp
  · have h := hT.gr.1 P s (fun g => hP g) hs f hf
    have hn : ‖Θ.act P s f‖ = ‖P f‖ := by
      have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := Θ.act P s f - P f) (y := P f)
        (ne_of_lt h)
      rw [sub_add_cancel] at h2
      rw [h2, max_eq_right h.le]
    rw [← hP f]
    exact Subtype.ext hn

theorem isClose_act_zero (hT : ThetaPushProperties k Ω p K a FF Θ Θi) : ∀ P, PreservesValuation (normValuation Ω) P → IsClose P (Θ.act P 0) := by
  intro P hP
  have h0 : ∀ i, ‖(0 : Fin e → Ω) i‖ ≤ 1 := fun i => by simp
  have hQ := preservesValuation_act hT hP h0
  have hQ2 := preservesValuation_act hT hQ h0
  have hadd := hT.add P 0 0 hP h0 h0
  rw [add_zero] at hadd
  have hc := (hT.cont _ _ 0 0 hQ2 hadd h0 (fun i => by simp)).2
  rw [(hT.inv _ 0 hQ h0).1, (hT.inv _ 0 hP h0).1] at hc
  exact isClose_symm hQ hP hc

end EventuallyOnCharts
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
