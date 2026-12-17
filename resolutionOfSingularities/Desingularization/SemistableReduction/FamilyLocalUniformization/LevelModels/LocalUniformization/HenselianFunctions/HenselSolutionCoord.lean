import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.AutStableHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace CompatibleIsometry
noncomputable section

open Classical in
theorem isHenselianFunctionWithResidue_henselSolution_coord {A : Type u} [CommRing A] {F : Type u} [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [IsAlgClosed F] {I : Ideal A} (p : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselSystem A I) (l : Fin p.m) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue I (fun π : A →+* F => if h : ∃ y, p.IsHenselSolution π y then h.choose l else 0) (p.y₀ l) := by
  refine ⟨p, MvPolynomial.X l, by simp, fun π hπ y hy => ?_⟩
  have hU := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianFunction_properties.1 A F I p π hπ
  have h : ∃ y, p.IsHenselSolution π y := ⟨y, hy⟩
  show (if h : ∃ y, p.IsHenselSolution π y then h.choose l else 0) = _
  rw [dif_pos h, hU.unique h.choose_spec hy]
  simp

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Classical in
theorem point_apply_henselianFunction_of_localHenselization [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) {L : IntermediateField k Ω}
    (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C.R)
    (σ : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hσ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S ![] σ) {A : Type u} [CommRing A] {I : Ideal A} {F : (A →+* Ω) → Ω} {a₀ : A}
    (hF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue I F a₀) (ψ : A →+* S) (hψ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint I ((S.val : S →+* Ω).comp ψ)) :
    ∃ h : F ((S.val : S →+* Ω).comp ψ) ∈ S, σ ⟨_, h⟩ = F ((σ : S →+* Ω).comp ψ) := by
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := hB.ground
  obtain ⟨p, z, -, hval⟩ := hF
  set ψΩ : A →+* Ω := (S.val : S →+* Ω).comp ψ with hψΩ
  obtain ⟨y, hy, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianFunction_properties.1 A Ω I p ψΩ hψ
  have hyS : ∀ l, y l ∈ S := fun l => by
    have hL := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianFunctionValuesMemHenselization_of_isGround hw L C A I _ (p.y₀ l) ψΩ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isHenselianFunctionWithResidue_henselSolution_coord (F := Ω) p l)
      (fun z => by rw [← hS]; exact (ψ z).2) hψ.2).1
    have h : ∃ y, p.IsHenselSolution ψΩ y := ⟨y, hy⟩
    have e : (if h : ∃ y, p.IsHenselSolution ψΩ y then h.choose l else 0) = y l := by
      rw [dif_pos h, (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianFunction_properties.1 A Ω I p ψΩ hψ).unique h.choose_spec hy]
    rw [e] at hL
    rw [← SetLike.mem_coe, hS]; exact hL
  let yS : Fin p.m → S := fun l => ⟨y l, hyS l⟩
  have hev : ∀ q : MvPolynomial (Fin p.m) A, eval₂ ψΩ y q = ((eval₂ ψ yS q : S) : Ω) := fun q => by
    have := MvPolynomial.eval₂_comp_left (S.val : S →+* Ω) ψ yS q
    exact this.symm
  have hσev : ∀ q : MvPolynomial (Fin p.m) A,
      σ (eval₂ ψ yS q) = eval₂ ((σ : S →+* Ω).comp ψ) ((σ : S →+* Ω) ∘ yS) q := fun q =>
    MvPolynomial.eval₂_comp_left (σ : S →+* Ω) ψ yS q
  have hadm : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint I ((σ : S →+* Ω).comp ψ) :=
    ⟨fun x => (hσ.1 (ψ x)).1, fun x hx => (hσ.1 (ψ x)).2 (hψ.2 x hx)⟩
  have hsol : p.IsHenselSolution ((σ : S →+* Ω).comp ψ) ((σ : S →+* Ω) ∘ yS) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h0 : eval₂ ψ yS (p.G i) = 0 := Subtype.ext (by rw [← hev]; exact hy.1 i)
      rw [← hσev, h0, map_zero]
    · have e : (σ : S →+* Ω) (yS i) - ((σ : S →+* Ω).comp ψ) (p.y₀ i) = σ (yS i - ψ (p.y₀ i)) := by
        simp [map_sub]
      rw [Function.comp_apply, e]
      exact (hσ.1 _).2 (by simpa [yS, ψΩ] using hy.2 i)
  have hFψ : F ψΩ = ((eval₂ ψ yS z : S) : Ω) := by rw [hval ψΩ hψ y hy, hev]
  refine ⟨by rw [hFψ]; exact (eval₂ ψ yS z).2, ?_⟩
  rw [hval _ hadm _ hsol, ← hσev]
  congr 1
  exact Subtype.ext hFψ

end
end CompatibleIsometry
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
