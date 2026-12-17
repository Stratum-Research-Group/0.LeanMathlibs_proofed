import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.AwaySpecialization
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartGenerators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.DegreeZeroSubring
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.MonomialGenerators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexMonomials
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RegularParameters
universe u

section

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ne_zero_of_regular_parameters {C : Type u} [CommRing C] [IsRegularLocalRing C] {m : ℕ} (z : Fin m → C)
    (hspan : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal C) (hdim : ringKrullDim C = m) (i : Fin m) :
    z i ≠ 0 := by
  classical
  intro h0
  set s : Finset C := (Finset.univ.erase i).image z with hsd
  have hs : Ideal.span (Set.range z) = Ideal.span (s : Set C) := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
      by_cases hj : j = i
      · subst hj; rw [h0]; exact zero_mem _
      · refine Ideal.subset_span ?_
        simp only [hsd, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨j, hj, rfl⟩
    · refine Ideal.span_mono ?_
      intro x hx
      simp only [hsd, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨j, _, rfl⟩ := hx
      exact ⟨j, rfl⟩
  have h1 := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le s
  have h2 : s.card ≤ m - 1 := Finset.card_image_le.trans (by simp [Finset.card_erase_of_mem])
  have h3 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := C)
  rw [← hspan, hs, hdim] at h3
  have h4 : (Ideal.span (s : Set C)).spanFinrank = m := by exact_mod_cast h3
  have := i.2
  omega

section
set_option synthInstance.maxHeartbeats 400000
variable {A : Type u} [CommRing A] {r : ℕ} {α β : ℕ} {m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {f s : A} {τ : Fin r → Fin 4} {g : Fin r → A}
  {R : Type u} [CommRing R] [Algebra A R] {ι : R →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f} {𝔓 : Ideal R} [𝔓.IsPrime]
  [IsDomain (Localization.AtPrime 𝔓)]

set_option maxHeartbeats 800000 in
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_update_mul_eq (hα : 1 ≤ α) (hι : Function.Injective ι)
    (hW : ∀ t : R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) (ι t) = 0 → t ∈ 𝔓) (D₀ : Fin r) (i : Fin 4) (x : A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g) hι 𝔓 hW (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) _
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s (Function.update τ D₀ i) (Function.update g D₀ x)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g) s) *
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D₀) (τ D₀) D₀ = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 x i D₀ := by
  classical
  have hR := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_ratio_mul hα hι hW (f ^ α * s ^ β) (Function.update τ D₀ i) (Function.update g D₀ x)
  have hne := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_chartGenerator_ne_zero hα hι hW
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.awaySpecialization_chartGenerator hα hι hW] at hne
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ D₀)] at hR hne
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ D₀)] at hR
  simp only [Function.update_self] at hR
  have hP : ∏ D ∈ Finset.univ.erase D₀, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (Function.update g D₀ x D) (Function.update τ D₀ i D) D =
      ∏ D ∈ Finset.univ.erase D₀, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D :=
    Finset.prod_congr rfl fun D hD => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hD), Function.update_of_ne (Finset.ne_of_mem_erase hD)]
  rw [hP] at hR
  have hne' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ α * s ^ β)) * ∏ D ∈ Finset.univ.erase D₀, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D ≠ 0 := by
    intro h; apply hne; rw [show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ α * s ^ β)) * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D₀) (τ D₀) D₀ *
      ∏ D ∈ Finset.univ.erase D₀, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D₀) (τ D₀) D₀ *
        (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationToFractionField 𝔓 r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A (f ^ α * s ^ β)) * ∏ D ∈ Finset.univ.erase D₀, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.specializedMonomial 𝔓 (g D) (τ D) D) by ring, h, mul_zero]
  refine mul_right_cancel₀ hne' ?_
  have e : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s (Function.update τ D₀ i) (Function.update g D₀ x) =
      algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (f ^ α * s ^ β) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.monomialGenerator (Function.update τ D₀ i) (Function.update g D₀ x) := rfl
  rw [e]
  linear_combination hR

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RegularParameters
