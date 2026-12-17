import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitsWithCoefficientsIn
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.UnitsWithCoeffsIn
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem radical_mono {R : Subalgebra vk.integer K} {I I' : Set K} (h : I ⊆ I') : radical R I ⊆ radical R I' := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hf, n, Submodule.span_mono h hn⟩

theorem mem_integralClosureIdeal_iff_mem_span (hIcl : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) (z : Subalgebra vk.integer K) (I : Set K) (x : K) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z I ↔ x ∈ Submodule.span z (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z I) := by
  have h := (hIcl.span (R := z) (I := I)).1
  constructor
  · intro hx
    exact Submodule.subset_span hx
  · intro hx
    rw [← h]
    exact hx

theorem span_colonIntegralClosureIdeal_eq (hIcl : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) (z : Subalgebra vk.integer K) (I : Set K) (μ : K) :
    span z {g | g * μ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z I} = {g | g * μ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z I} := by
  ext g
  constructor
  · intro hg
    change g ∈ Submodule.span z {g | g * μ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z I} at hg
    show g * μ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z I
    rw [mem_integralClosureIdeal_iff_mem_span hIcl]
    induction hg using Submodule.span_induction with
    | mem x hx => exact (mem_integralClosureIdeal_iff_mem_span hIcl z I _).1 hx
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx
  · intro hg
    exact Submodule.subset_span hg

theorem mapsCoeffsInto_colonIntegralClosureIdeal (hIcl : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) {σ : Type} (z : Subalgebra vk.integer K) (I : Set K) {μ : K}
    (τ : K →ₐ[k] MvPowerSeries σ K) (hs : BallFamilies.ScalesByUnit (z : Set K) τ μ)
    (hk : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z I, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z I) (τ f)) : BallFamilies.MapsCoeffsInto τ (span z {g | g * μ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z I}) := by
  rw [span_colonIntegralClosureIdeal_eq hIcl]
  intro f hf d
  obtain ⟨u, hu, hu1, hτμ⟩ := hs
  obtain ⟨v, hv, huv⟩ := exists_hasCoeffsIn_mul_eq_one_of_constantCoeff z hu hu1
  have heq : v * τ (f * μ) = τ f * C μ := by
    rw [map_mul, hτμ]
    linear_combination (τ f * C μ) * huv
  have hc := hasCoeffsIn_submodule_mul z (Submodule.span z (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z I)) hv
    (G := τ (f * μ)) (fun d' => Submodule.subset_span (hk _ hf d')) d
  rw [heq, coeff_mul_C] at hc
  show coeff d (τ f) * μ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z I
  exact (mem_integralClosureIdeal_iff_mem_span hIcl z I _).2 hc

theorem one_mem_span_coeff_of_one_mem_span_coeff_div {σ : Type} (z : Subalgebra vk.integer K) (JJ Jz : Set K) {μ : K} (hμ0 : μ ≠ 0)
    (τ : K →ₐ[k] MvPowerSeries σ K) {u : MvPowerSeries σ K} (hu : HasCoeffsIn (z : Set K) u) (hτμ : τ μ = C μ * u)
    (hdiv : ∀ f ∈ JJ, f / μ ∈ Jz)
    (h1 : (1 : K) ∈ span z {g | ∃ f ∈ JJ, ∃ d, g = coeff d (τ f) / μ}) :
    (1 : K) ∈ span z {g | ∃ f ∈ Jz, ∃ d, g = coeff d (τ f)} := by
  have hsub : {g | ∃ f ∈ JJ, ∃ d, g = coeff d (τ f) / μ} ⊆
      (Submodule.span z {g | ∃ f ∈ Jz, ∃ d, g = coeff d (τ f)} : Set K) := by
    rintro g ⟨f, hf, d, rfl⟩
    have hfe : τ f = C μ * (u * τ (f / μ)) := by
      rw [← mul_assoc, ← hτμ, ← map_mul, mul_div_cancel₀ _ hμ0]
    have hc := hasCoeffsIn_submodule_mul z (Submodule.span z {g | ∃ f ∈ Jz, ∃ d, g = coeff d (τ f)}) hu
      (G := τ (f / μ)) (fun d' => Submodule.subset_span ⟨f / μ, hdiv f hf, d', rfl⟩) d
    rw [hfe, coeff_C_mul, mul_div_cancel_left₀ _ hμ0]
    exact hc
  exact Submodule.span_le.2 hsub h1

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.UnitsWithCoeffsIn
