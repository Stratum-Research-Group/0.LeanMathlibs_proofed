import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ConjugateCanonicalForm
open MvPolynomial

universe u

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ResidueReduction Desingularization.SemistableReduction.RegularModels.AnalyticFrame.UpperTriangularCanonicalForm

theorem exists_canonical_form_upperTriangular {p : ℕ} [Fact p.Prime] (hS : Spectrum.{u} p) : CanonicalChart.{u} p := by
  intro κ _ _ _ m J hJ hγ
  obtain ⟨S, EB, γ, a₀, l₀, hγD, h1, hz, hmax⟩ := exists_canonicalForm hS hJ hγ
  haveI := infinite_of_isSepClosed p κ
  refine ⟨γ, a₀, l₀, ?_, ?_, ?_, ?_⟩
  · have := hγD.1
    rwa [RingHom.comp_id] at this
  · exact oneParameterSubgroup_mem S EB (RingHom.id κ) (separableHom_of_surjective p _ Function.surjective_id) hγD
  · intro h
    rw [h] at h1
    by_cases hh : a₀ = l₀
    · subst hh
      simp [Polynomial.coeff_one] at h1
    · simp [Matrix.one_apply_ne hh] at h1
  · intro E _ T₁ T₂ A hT₁ _ hA hdiag hAJ i
    exact exists_conj_canonicalForm hS hJ S EB γ a₀ l₀ hγD h1 hz hmax T₁ T₂ hT₁ A hA hdiag hAJ i

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
