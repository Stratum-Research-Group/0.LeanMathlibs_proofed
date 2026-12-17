import Mathlib
import Foliation.Curves.GlobalStep.DerivationIntegralAtHeightOnePrime

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels GlobalStep

universe u

theorem rootScaledDerivationPreservesKummerNormalisation : RootScaledDerivationPreservesKummerNormalisation.{u} := by
  intro k K _ _ _ _ D X W V hXv hZ3 hW hpg A hA hAV l hl m G hm hG r T hT0 hTE L _ _ _ _ g t hg ht hadj
    δ hδ A' hA'
  have hmem : ∀ x, x ∈ A' ↔ IsIntegral A x := fun x => by rw [← SetLike.mem_coe, hA']; rfl
  have hgalg : ∀ z ∈ insert g (Set.range t), IsAlgebraic K z := by
    rintro z (rfl | ⟨i, rfl⟩)
    · exact ⟨Polynomial.X ^ m - Polynomial.C G, Polynomial.X_pow_sub_C_ne_zero hm G, by simp [hg]⟩
    · exact ⟨Polynomial.X ^ m - Polynomial.C (T i), Polynomial.X_pow_sub_C_ne_zero hm (T i), by simp [ht i]⟩
  have hA'ch : IsAffineChart A' :=
    isChart_integralClosure_of_finite A hA (insert g (Set.range t)) ((Set.finite_range t).insert g) hgalg hadj A' hA'
  have := perfectBaseField_of_charZero' k
  obtain ⟨hA'n, hA'fr, hA'ic, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isNoetherian_isNormal_finiteType_of_isChart hA'ch
  have hloc : ∀ x₀ : L, (∀ P : Ideal A', P.IsPrime → P.height = 1 → x₀ ∈ localizationAt A' P) → x₀ ∈ A' := by
    intro x₀ h
    obtain ⟨a, ha⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.normalEqInfLocalizationsHeightOne.{u} (↥A') L x₀ (fun p hp hp1 => by
      obtain ⟨a, b, hb, e⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hp).1 (h p hp hp1)
      refine ⟨a, b, hb, ?_⟩
      show x₀ * (b : L) = a
      rw [e, div_mul_cancel₀ _ (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.coe_ne_zero_of_not_mem hb)])
    rw [ha]; exact a.2
  refine ⟨fun x hx => hloc _ (fun P hP hP1 => ?_), fun f hf hcond => ?_⟩
  · haveI := hP
    exact (derivation_logDer_mem_localizationAt_heightOne D X W V hXv hZ3 hW hpg A hA hAV l hl m G hm hG r T hT0 hTE g t hg ht hadj δ hδ A' hmem
      hA'ch P hP1).1 x hx
  · rw [div_eq_mul_inv]
    refine hloc _ (fun P hP hP1 => ?_)
    haveI := hP
    exact (derivation_logDer_mem_localizationAt_heightOne D X W V hXv hZ3 hW hpg A hA hAV l hl m G hm hG r T hT0 hTE g t hg ht hadj δ hδ A' hmem
      hA'ch P hP1).2 f hf (hcond P hP hP1)

end Foliation.Curves.GlobalStep
