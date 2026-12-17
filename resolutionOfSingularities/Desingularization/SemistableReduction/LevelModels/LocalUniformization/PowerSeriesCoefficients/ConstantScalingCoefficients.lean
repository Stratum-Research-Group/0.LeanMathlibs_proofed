import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoefficientSpanUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SpanCoeffs
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem hasCoeffsIn_symm_C_of_mem {σ : Type} (τ : PowerSeriesHom vk K σ) (θ : MvPowerSeries σ K ≃ₐ[k] MvPowerSeries σ K)
    (hθ : ∀ I : Set K, (∃ S : AddSubgroup K, (S : Set K) = I) → MapsCoeffsInto τ I → ∀ F, HasCoeffsIn I (θ F) ↔ HasCoeffsIn I F)
    {R : Subalgebra vk.integer K} {I : Set K} {f : K} (hIs : span R I = I) (hI : MapsCoeffsInto τ I) (hf : f ∈ I) :
    HasCoeffsIn I (θ.symm (C f)) := by
  refine (hθ I (exists_addSubgroup_coe_eq_of_span_eq hIs) hI _).mp ?_
  rw [θ.apply_symm_apply]
  exact hasCoeffsIn_C_of_span_eq hIs hf

theorem exists_hasCoeffsIn_mul_C_eq_mul {σ : Type} (τ : PowerSeriesHom vk K σ) (θ : MvPowerSeries σ K ≃ₐ[k] MvPowerSeries σ K) (hθC : ∀ f, θ (C f) = τ f)
    (hθ : ∀ I : Set K, (∃ S : AddSubgroup K, (S : Set K) = I) → MapsCoeffsInto τ I → ∀ F, HasCoeffsIn I (θ F) ↔ HasCoeffsIn I F)
    {z : Subalgebra vk.integer K} {I : Set K} {b g f : K} (hz : MapsCoeffsInto τ z) (hIs : span z I = I) (hI : MapsCoeffsInto τ I)
    (hbI : ∀ x ∈ I, b * x ∈ span z {g}) (hf : f ∈ I) :
    ∃ F, HasCoeffsIn (z : Set K) F ∧ τ b * C f = τ g * F := by
  set H := θ.symm (C f) with hHdef
  have hH : HasCoeffsIn I H := hasCoeffsIn_symm_C_of_mem τ θ hθ hIs hI hf
  have h : ∀ d, ∃ c ∈ z, b * coeff d H = g * c := fun d => by
    have := hbI _ (hH d)
    simp only [span, SetLike.mem_coe] at this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨a, a.2, by rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  choose c hcz hc using h
  obtain ⟨F', hF'⟩ : ∃ F' : MvPowerSeries σ K, ∀ d, coeff d F' = c d := ⟨fun d => c d, fun d => rfl⟩
  refine ⟨θ F', (hθ (z : Set K) (exists_addSubgroup_coe_eq_subalgebra z) hz _).mpr fun d => by rw [hF']; exact hcz d, ?_⟩
  have hmul : C b * H = C g * F' := by
    ext d; rw [coeff_C_mul, coeff_C_mul, hc, hF']
  calc τ b * C f = θ (C b) * θ H := by rw [hθC, hHdef, θ.apply_symm_apply]
    _ = θ (C b * H) := (map_mul θ _ _).symm
    _ = θ (C g * F') := by rw [hmul]
    _ = τ g * θ F' := by rw [map_mul, hθC]

theorem isUnit_apply_of_ne_zero {σ : Type} (τ : PowerSeriesHom vk K σ) (hm : IsDeformationMap τ) {g : K} (hg : g ≠ 0) : IsUnit (τ g) := by
  have h0 : constantCoeff (τ g) ≠ 0 := by rw [hm g]; exact hg
  have h1 := MvPowerSeries.mul_inv_cancel _ h0
  exact ⟨⟨τ g, (τ g)⁻¹, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SpanCoeffs
