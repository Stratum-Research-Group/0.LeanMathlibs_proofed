import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace SecondChartPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_point_le_max {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1) (f : S) :
    ‖π f‖ ≤ max ‖π f - f‖ ‖(f : Ω)‖ := by
  calc ‖π f‖ = ‖(π f - (f : Ω)) + (f : Ω)‖ := by rw [sub_add_cancel]
    _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _

theorem norm_point_le_one {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1) (f : S)
    (hf : ‖(f : Ω)‖ ≤ 1) : ‖π f‖ ≤ 1 :=
  (norm_point_le_max π hπ f).trans (max_le (hπ f).le hf)

theorem norm_point_lt_one {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1) (f : S)
    (hf : ‖(f : Ω)‖ < 1) : ‖π f‖ < 1 :=
  (norm_point_le_max π hπ f).trans_lt (max_lt (hπ f) hf)

theorem isAdmissiblePoint_comp_of_near {A : Type u} [CommRing A] {I : Ideal A} {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (σ : A →+* S)
    (hσ : IsAdmissiblePoint I ((S.val : S →+* Ω).comp σ)) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1) :
    IsAdmissiblePoint I ((π : S →+* Ω).comp σ) :=
  ⟨fun z => norm_point_le_one π hπ (σ z) (hσ.1 z), fun z hz => norm_point_lt_one π hπ (σ z) (hσ.2 z hz)⟩

theorem exists_henselianFunction_comp_point_eq [CompleteSpace Ω] [IsAlgClosed Ω] (hL : HenselianFunctionValuesMemHenselization k Ω) {L : IntermediateField k Ω}
    (C : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C.R)
    {A : Type u} [CommRing A] (I : Ideal A) (F : (A →+* Ω) → Ω) (a₀ : A) (hF : IsHenselianFunctionWithResidue I F a₀)
    (σ : A →+* S) (hσ : IsAdmissiblePoint I ((S.val : S →+* Ω).comp σ))
    (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1) :
    ∃ z : S, (z : Ω) = F ((S.val : S →+* Ω).comp σ) ∧ F ((π : S →+* Ω).comp σ) = π z := by
  classical
  obtain ⟨p, zz, -, hzF⟩ := hF
  have hSol : ExistsUniqueHenselSolution A Ω I := henselianFunction_properties.1 A Ω I
  set σ₀ : A →+* Ω := (S.val : S →+* Ω).comp σ with hσ₀
  obtain ⟨y, hy, -⟩ := hSol p σ₀ hσ
  have hyS : ∀ j, y j ∈ S := by
    intro j
    let G : (A →+* Ω) → Ω := fun τ => if h : ∃ y', p.IsHenselSolution τ y' then h.choose j else 0
    have hG : IsHenselianFunctionWithResidue I G (p.y₀ j) := by
      refine ⟨p, X j, by simp, fun τ hτ y' hy' => ?_⟩
      have hex : ∃ y', p.IsHenselSolution τ y' := ⟨y', hy'⟩
      have e : hex.choose = y' := (hSol p τ hτ).unique hex.choose_spec hy'
      simp only [G, dif_pos hex, e, eval₂_X]
    have hv : G σ₀ = y j := by
      have hex : ∃ y', p.IsHenselSolution σ₀ y' := ⟨y, hy⟩
      have e : hex.choose = y := (hSol p σ₀ hσ).unique hex.choose_spec hy
      simp only [G, dif_pos hex, e]
    have h1 := (hL L C A I G (p.y₀ j) σ₀ hG (fun z => by
      have : (σ z : Ω) ∈ (S : Set Ω) := (σ z).2
      rw [hS] at this; exact this) hσ.2).1
    rw [hv, ← hS] at h1; exact h1
  let yS : Fin p.m → S := fun j => ⟨y j, hyS j⟩
  have hyc : (S.val : S →+* Ω) ∘ yS = y := rfl
  refine ⟨eval₂ σ yS zz, ?_, ?_⟩
  · have e := eval₂_comp_left (S.val : S →+* Ω) σ yS zz
    rw [hyc] at e
    rw [hzF σ₀ hσ y hy]; exact e
  · have hσ₁ := isAdmissiblePoint_comp_of_near σ hσ π hπ
    have hsol : p.IsHenselSolution ((π : S →+* Ω).comp σ) ((π : S →+* Ω) ∘ yS) := by
      refine ⟨fun i => ?_, fun j => ?_⟩
      · rw [← eval₂_comp_left]
        have h0 : eval₂ σ yS (p.G i) = 0 := by
          apply Subtype.ext
          have e := eval₂_comp_left (S.val : S →+* Ω) σ yS (p.G i)
          rw [hyc] at e
          show ((eval₂ σ yS (p.G i) : S) : Ω) = 0
          exact e.trans (hy.1 i)
        rw [h0, map_zero]
      · have hd : ‖((yS j - σ (p.y₀ j) : S) : Ω)‖ < 1 := by
          have := hy.2 j
          simpa [yS, σ₀] using this
        have := norm_point_lt_one π hπ _ hd
        simpa [map_sub] using this
    rw [hzF _ hσ₁ _ hsol, ← eval₂_comp_left]
    rfl

end SecondChartPoints
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
