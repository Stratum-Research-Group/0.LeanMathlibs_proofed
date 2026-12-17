import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ImagePointNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem map_div_mul_map_div {N₁ : ℕ} {s : Fin (N₁ + 1) → L} (hs : ∀ i, s i ≠ 0) {a₀ a : Fin (N₁ + 1)}
    (h0 : ∀ i, s i / s a₀ ∈ ξ) (h1 : ∀ i, s i / s a ∈ ξ) (i : Fin (N₁ + 1)) :
    ρ ⟨s i / s a, h1 i⟩ * ρ ⟨s a / s a₀, h0 a⟩ = ρ ⟨s i / s a₀, h0 i⟩ := by
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  show s i / s a * (s a / s a₀) = s i / s a₀
  field_simp [hs a, hs a₀]

theorem map_div_ne_zero {N₁ : ℕ} {s : Fin (N₁ + 1) → L} (hs : ∀ i, s i ≠ 0) {a₀ a : Fin (N₁ + 1)}
    (h0 : ∀ i, s i / s a₀ ∈ ξ) (h1 : ∀ i, s i / s a ∈ ξ) : ρ ⟨s a / s a₀, h0 a⟩ ≠ 0 := by
  intro h
  have e := map_div_mul_map_div (ρ := ρ) hs h0 h1 a₀
  rw [h, mul_zero] at e
  have e1 : ρ ⟨s a₀ / s a₀, h0 a₀⟩ = 1 := by
    have : (⟨s a₀ / s a₀, h0 a₀⟩ : ξ) = 1 := Subtype.ext (by simp [hs a₀])
    rw [this, map_one]
  rw [e1] at e
  exact zero_ne_one e

theorem imagePoint_projectiveChart {N₁ : ℕ} {s : Fin (N₁ + 1) → L} (hs : ∀ i, s i ≠ 0) {a₀ a : Fin (N₁ + 1)}
    (h0 : ∀ i, s i / s a₀ ∈ ξ) (h1 : ∀ i, s i / s a ∈ ξ) {N₂ : ℕ} (t : Fin (N₂ + 1) → M)
    (ht : Set.range t = {z | z ≠ 0 ∧ ∃ i, z = ρ ⟨s i / s a₀, h0 i⟩}) (b : Fin (N₂ + 1))
    (htb : t b = ρ ⟨s a / s a₀, h0 a⟩) :
    imagePoint ξ ρ (projectiveChart (k := Λ) s a) = projectiveChart (k := Λ) t b := by
  have hne := map_div_ne_zero (ρ := ρ) hs h0 h1
  have hq : ∀ i, ρ ⟨s i / s a, h1 i⟩ = ρ ⟨s i / s a₀, h0 i⟩ / ρ ⟨s a / s a₀, h0 a⟩ := fun i =>
    eq_div_of_mul_eq hne (map_div_mul_map_div hs h0 h1 i)
  have hPξ : projectiveChart (k := Λ) s a ≤ ξ := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h1 i)
  apply le_antisymm
  · refine imagePoint_le_of_le_comap (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    refine mem_comap.2 ⟨h1 i, ?_⟩
    rw [hq i]
    by_cases hz : ρ ⟨s i / s a₀, h0 i⟩ = 0
    · rw [hz, zero_div]; exact Subalgebra.zero_mem _
    · have hmem : ρ ⟨s i / s a₀, h0 i⟩ ∈ Set.range t := by rw [ht]; exact ⟨hz, i, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      rw [← hj, ← htb]
      exact ExistsClosedEmbeddingIntoAmbient.ProjectiveCharts.div_mem_projectiveChart t b j
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    have hmem : t j ∈ Set.range t := ⟨j, rfl⟩
    rw [ht] at hmem
    obtain ⟨-, i, hi⟩ := hmem
    show t j / t b ∈ imagePoint ξ ρ (projectiveChart (k := Λ) s a)
    rw [hi, htb, ← hq i]
    exact apply_mem_imagePoint hPξ (ExistsClosedEmbeddingIntoAmbient.ProjectiveCharts.div_mem_projectiveChart s a i)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
