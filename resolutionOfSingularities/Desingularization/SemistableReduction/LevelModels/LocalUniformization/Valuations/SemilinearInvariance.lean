import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.SemilinearMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.LocalUniformizationReductions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.SemilinearTransport
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {σ : Ω ≃+* Ω} {τ : k ≃+* k}

theorem apply_mem_groundValuationRing_iff (h : IsSemilinear σ τ) (hO : ∀ a, w (σ a) ≤ 1 ↔ w a ≤ 1) (c : k) : τ c ∈ groundValuationRing k w ↔ c ∈ groundValuationRing k w := by
  change τ c ∈ (w.comap (algebraMap k Ω)).integer ↔ c ∈ (w.comap (algebraMap k Ω)).integer
  rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff, Valuation.comap_apply, Valuation.comap_apply, ← h c, hO]

noncomputable def restrictToGroundValuationRing (h : IsSemilinear σ τ) (hO : ∀ a, w (σ a) ≤ 1 ↔ w a ≤ 1) : groundValuationRing k w →+* groundValuationRing k w :=
  (τ.toRingHom.comp (groundValuationRing k w).subtype).codRestrict (groundValuationRing k w) fun c => (apply_mem_groundValuationRing_iff h hO c).2 c.2

theorem coe_restrictToGroundValuationRing (h : IsSemilinear σ τ) (hO : ∀ a, w (σ a) ≤ 1 ↔ w a ≤ 1) (c : groundValuationRing k w) :
    ((restrictToGroundValuationRing h hO c : groundValuationRing k w) : k) = τ c := rfl

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.SemilinearTransport
