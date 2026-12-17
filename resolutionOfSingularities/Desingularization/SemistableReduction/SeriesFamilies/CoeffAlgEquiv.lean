import Desingularization.SemistableReduction.SeriesFamilies.SpanInMul
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.PrincipalSpans
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_symm_C {σ : Type} (τ : SeriesAlgHom k K σ) (θ : MvPowerSeries σ K ≃ₐ[k] MvPowerSeries σ K)
    (hθ : ∀ I : Set K, (∃ S : AddSubgroup K, (S : Set K) = I) → PreservesCoeffs τ I → ∀ F, HasCoeffsIn I (θ F) ↔ HasCoeffsIn I F)
    {R : Subalgebra k K} {I : Set K} {f : K} (hIs : Desingularization.LogRegularModels.spanIn R I = I) (hI : PreservesCoeffs τ I) (hf : f ∈ I) :
    HasCoeffsIn I (θ.symm (C f)) := by
  refine (hθ I (exists_addSubgroup_coe_eq_of_spanIn_eq hIs) hI _).mp ?_
  rw [θ.apply_symm_apply]
  exact hasCoeffsIn_C_of_mem hIs hf

theorem exists_hasCoeffsIn_apply_mul_C_eq {σ : Type} (τ : SeriesAlgHom k K σ) (θ : MvPowerSeries σ K ≃ₐ[k] MvPowerSeries σ K) (hθC : ∀ f, θ (C f) = τ f)
    (hθ : ∀ I : Set K, (∃ S : AddSubgroup K, (S : Set K) = I) → PreservesCoeffs τ I → ∀ F, HasCoeffsIn I (θ F) ↔ HasCoeffsIn I F)
    {z : Subalgebra k K} {I : Set K} {b g f : K} (hz : PreservesCoeffs τ z) (hIs : Desingularization.LogRegularModels.spanIn z I = I) (hI : PreservesCoeffs τ I)
    (hbI : ∀ x ∈ I, b * x ∈ Desingularization.LogRegularModels.spanIn z {g}) (hf : f ∈ I) :
    ∃ F, HasCoeffsIn (z : Set K) F ∧ τ b * C f = τ g * F := by
  set H := θ.symm (C f) with hHdef
  have hH : HasCoeffsIn I H := hasCoeffsIn_symm_C τ θ hθ hIs hI hf
  have h : ∀ d, ∃ c ∈ z, b * coeff d H = g * c := fun d => by
    have := hbI _ (hH d)
    simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at this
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

theorem isUnit_apply_of_ne_zero {σ : Type} (τ : SeriesAlgHom k K σ) (hm : IsDeformation τ) {g : K} (hg : g ≠ 0) : IsUnit (τ g) := by
  have h0 : constantCoeff (τ g) ≠ 0 := by rw [hm g]; exact hg
  have h1 := MvPowerSeries.mul_inv_cancel _ h0
  exact ⟨⟨τ g, (τ g)⁻¹, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

end Desingularization.SemistableReduction.BallFamilies.PrincipalSpans
