import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DeckTransformationInclusion
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {j : ℕ} {P : Type u}
  [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem exists_fiber_extension_lift (hFZ : FiniteZeros.{u}) (G : GlobalFrame p j P) (β : Fin j → G.O) (hH : PropertyDatum k p G β) (ρ : ℝ)
    (Δ : Set (Fin j → G.O)) (hρ : ρ < 1) (hΔ : IsDeckTransformationSet G β ρ Δ) : genericDivisor k p G β Δ := by
  haveI := charP_of_charP k P p
  haveI := hH.big.ac
  haveI := completeSpace_of_le hH.big
  obtain ⟨Q, iQ1, iQ2, iQ3, ξ, g, τ, hQ, hξ, hτ0, hC⟩ := hH.gen
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  refine ⟨Q, iQ1, iQ2, iQ3, ξ, g, τ, hQ, hξ, hτ0, hC.1, hC.2.1, hC.2.2.1, ?_, ?_⟩
  · by_cases hρ0 : 0 ≤ ρ
    swap
    · rintro _ ⟨δ, hδ, rfl⟩
      refine ⟨_, ⟨δ, hδ, rfl⟩, fun m => ?_⟩
      exfalso
      have h1 := ((hΔ δ).1 hδ).2.1 m
      linarith [supNorm_nonneg ((δ m : series j P) - X m)]
    obtain ⟨σ, hσ, hσ0, hστ, hτσ⟩ := isAutomorphism_inv j Q τ hC.2.1 hτ0
    have BK := fun δ0 (h : δ0 ∈ Δ) => deckTransformation_symm hFZ hH.big G β hH.jc ξ hξ g hC.1 hC.2.1 hτ0 hσ
      hσ0 hστ hτσ hC.2.2.1 hρ0 hρ hΔ δ0 h
    choose! Φ hΦΔ hΦ using BK
    have hfin := finite_exceptionalSet hFZ hH.big G β hH.jc hρ0 hρ hΔ
    have hAτ : IsAdmissible ρ τ := isAdmissible_of_isAutomorphism hC.2.1 hτ0 hρ0
    have hAσ : IsAdmissible ρ σ := isAdmissible_of_isAutomorphism hσ hσ0 hρ0
    have hbD : ∀ δ0 ∈ Δ, ∀ m, IsBounded (map ξ (taylorDerivation G δ0 m)) := fun δ0 h m => by
      have h2 := (map_taylorExpand_displacement G δ0 ξ hξ ((hΔ δ0).1 h).2.1 m).1
      simpa using hasBoundedCoeffs_add h2 (hasBoundedCoeffs_X m)
    have hinj : Set.InjOn Φ Δ := fun δ0 h0 δ0' h0' he => by
      apply taylorExpand_injective G ξ
      intro m
      apply comp_injective hAτ hAσ hρ0 hρ hστ (hbD δ0 h0 m) (hbD δ0' h0' m)
      rw [hΦ δ0 h0 m, hΦ δ0' h0' m, he]
    have hbij := (hfin.injOn_iff_bijOn_of_mapsTo (fun δ0 h0 => hΦΔ δ0 h0)).1 hinj
    rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨δ0, hδ0, hΦδ0⟩ := hbij.surjOn hδ
    refine ⟨_, ⟨δ0, hδ0, rfl⟩, fun m => ?_⟩
    have h3 := hΦ δ0 hδ0 m
    rw [hΦδ0, map_taylorExpand] at h3
    exact h3
  · by_cases hρ0 : 0 ≤ ρ
    swap
    · rintro _ ⟨δ, hδ, rfl⟩
      refine ⟨_, ⟨δ, hδ, rfl⟩, fun m => ?_⟩
      exfalso
      have h1 := ((hΔ δ).1 hδ).2.1 m
      linarith [supNorm_nonneg ((δ m : series j P) - X m)]
    obtain ⟨σ, hσ, hσ0, hστ, hτσ⟩ := isAutomorphism_inv j Q τ hC.2.1 hτ0
    rintro _ ⟨δ0, hδ0, rfl⟩
    obtain ⟨δ1, hδ1, heq⟩ := deckTransformation_symm hFZ hH.big G β hH.jc ξ hξ g hC.1 hC.2.1 hτ0 hσ
      hσ0 hστ hτσ hC.2.2.1 hρ0 hρ hΔ δ0 hδ0
    refine ⟨_, ⟨δ1, hδ1, rfl⟩, fun m => ?_⟩
    have h4 := heq m
    rw [map_taylorExpand] at h4
    exact h4

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
