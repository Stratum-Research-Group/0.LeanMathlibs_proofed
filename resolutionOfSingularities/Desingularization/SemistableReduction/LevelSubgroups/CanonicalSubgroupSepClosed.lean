import Desingularization.SemistableReduction.LevelSubgroups.CurveBaseChange
open MvPolynomial

universe u

namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames.CoefficientRetraction Desingularization.SemistableReduction.AnalyticFrames.BoundedLevelCurve

theorem hasCanonicalOfIsSepClosed_of_separableSpecialization {p : ℕ} [Fact p.Prime] (hS : SeparableSpecialization.{u} p) : HasCanonicalOfIsSepClosed.{u} p := by
  intro κ _ _ _ m J hJ hγ
  obtain ⟨S, EB, γ, a₀, l₀, hγD, h1, hz, hmax⟩ := exists_maximal_positionRank_boundedLevelCurve hS hJ hγ
  haveI := infinite_of_isSepClosed p κ
  refine ⟨γ, a₀, l₀, ?_, ?_, ?_, ?_⟩
  · have h0 := hγD.1
    rwa [RingHom.comp_id] at h0
  · exact isOneParameterSubgroup_of_isBoundedLevelCurve S EB (RingHom.id κ) (isSeparableHom_of_surjective p _ Function.surjective_id) hγD
  · intro h
    rw [h] at h1
    by_cases hh : a₀ = l₀
    · subst hh
      simp [Polynomial.coeff_one] at h1
    · simp [Matrix.one_apply_ne hh] at h1
  · intro E _ T₁ T₂ A hT₁ _ hA hdiag hAJ i
    exact map_coeff_mul_eq_pow_smul_mul hS hJ S EB γ a₀ l₀ hγD h1 hz hmax T₁ T₂ hT₁ A hA hdiag hAJ i

end Desingularization.SemistableReduction.AnalyticFrames
