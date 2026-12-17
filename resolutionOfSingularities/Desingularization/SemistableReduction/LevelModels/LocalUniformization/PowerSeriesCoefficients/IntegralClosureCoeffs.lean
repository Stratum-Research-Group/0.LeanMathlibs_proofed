import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.OpenSubspaceSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
open scoped Pointwise
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def SeriesCoeffsInIntegralClosure {σ : Type} (R : Subalgebra vk.integer K) (τ : K → MvPowerSeries σ K) (M : Submodule R K) : Prop :=
  ∀ f ∈ M, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (M : Set K)) (τ f)

theorem span_integralClosureIdeal (hIcl : IntegralClosureOfIdealProperties vk) {R : Subalgebra vk.integer K} {S : Set K} : span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R S) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R S := hIcl.span.1

theorem seriesCoeffsInIntegralClosure_span (hIcl : IntegralClosureOfIdealProperties vk) (hKeep : CoeffPreservationProperties vk) {σ : Type} {R : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {S : Set K}
    (hK : MapsCoeffsInto τ R) (h : ∀ f ∈ S, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R S) (τ f)) : SeriesCoeffsInIntegralClosure R τ (Submodule.span R S) := by
  intro f hf
  have e : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((Submodule.span R S : Submodule R K) : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R S := hIcl.span.2.1
  rw [e]
  have := hKeep.kspan τ hK (T := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R S) (fun g hg => by rw [span_integralClosureIdeal hIcl]; exact h g hg) f hf
  rwa [span_integralClosureIdeal hIcl] at this

theorem seriesCoeffsInIntegralClosure_mul (hIcl : IntegralClosureOfIdealProperties vk) (hKeep : CoeffPreservationProperties vk) {σ : Type} {R : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {M N : Submodule R K}
    (hK : MapsCoeffsInto τ R) (hM : SeriesCoeffsInIntegralClosure R τ M) (hN : SeriesCoeffsInIntegralClosure R τ N) : SeriesCoeffsInIntegralClosure R τ (M * N) := by
  classical
  have hMN : M * N = Submodule.span R ((M : Set K) * (N : Set K)) := by
    rw [← Submodule.span_mul_span, Submodule.span_eq, Submodule.span_eq]
  intro f hf
  rw [hMN] at hf
  have := hKeep.kspan τ hK (T := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((M * N : Submodule R K) : Set K)) (S := (M : Set K) * (N : Set K)) ?_ f hf
  · rwa [span_integralClosureIdeal hIcl] at this
  intro g hg d
  obtain ⟨a, ha, b, hb, rfl⟩ := hg
  rw [span_integralClosureIdeal hIcl, map_mul, MvPowerSeries.coeff_mul]
  have e2 : ((Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((M * N : Submodule R K) : Set K)) : Submodule R K) : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((M * N : Submodule R K) : Set K) := span_integralClosureIdeal hIcl
  rw [← e2]
  refine Submodule.sum_mem _ (fun p _ => Submodule.subset_span ?_)
  have h1 := hIcl.mul (hM a ha p.1) (hN b hb p.2)
  rwa [Submodule.span_eq, Submodule.span_eq] at h1

theorem seriesCoeffsInIntegralClosure_one (hIcl : IntegralClosureOfIdealProperties vk) {σ : Type} {R : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} (hK : MapsCoeffsInto τ R) : SeriesCoeffsInIntegralClosure R τ 1 := by
  intro f hf d
  obtain ⟨y, rfl⟩ := Submodule.mem_one.mp hf
  have h1 : coeff d (τ (algebraMap R K y)) ∈ R := hK _ y.2 d
  have h2 : ((Submodule.span R ((1 : Submodule R K) : Set K) : Submodule R K) : Set K) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((1 : Submodule R K) : Set K) := hIcl.span.2.2.1
  rw [Submodule.span_eq] at h2
  exact h2 (Submodule.mem_one.mpr ⟨⟨_, h1⟩, rfl⟩)

theorem seriesCoeffsInIntegralClosure_pow (hIcl : IntegralClosureOfIdealProperties vk) (hKeep : CoeffPreservationProperties vk) {σ : Type} {R : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {M : Submodule R K}
    (hK : MapsCoeffsInto τ R) (hM : SeriesCoeffsInIntegralClosure R τ M) : ∀ n : ℕ, SeriesCoeffsInIntegralClosure R τ (M ^ n)
  | 0 => by rw [pow_zero]; exact seriesCoeffsInIntegralClosure_one hIcl hK
  | n + 1 => by rw [pow_succ]; exact seriesCoeffsInIntegralClosure_mul hIcl hKeep hK (seriesCoeffsInIntegralClosure_pow hIcl hKeep hK hM n) hM

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
