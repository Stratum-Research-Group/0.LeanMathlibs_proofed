import Desingularization.LogResolution.IsometricExtensions.DeckSetTaylor
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {j : ℕ} {P : Type u}
  [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem genericConjugateToOrigin_of_isDeckSet (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (ρ : ℝ)
    (Δ : Set (Fin j → G.O)) (hρ : ρ < 1) (hΔ : IsDeckSet G β ρ Δ) : GenericConjugateToOrigin k p G β Δ := by
  haveI := charP_of_algebra k P p
  haveI := hH.big.ac
  haveI := completeSpace_of_isLargeValuedField hH.big
  obtain ⟨Q, iQ1, iQ2, iQ3, ξ, g, τ, hQ, hξ, hτ0, hC⟩ := hH.gen
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  refine ⟨Q, iQ1, iQ2, iQ3, ξ, g, τ, hQ, hξ, hτ0, hC.1, hC.2.1, hC.2.2.1, ?_, ?_⟩
  · by_cases hρ0 : 0 ≤ ρ
    swap
    · rintro _ ⟨δ, hδ, rfl⟩
      refine ⟨_, ⟨δ, hδ, rfl⟩, fun m => ?_⟩
      exfalso
      have h1 := ((hΔ δ).1 hδ).2.1 m
      linarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m)]
    obtain ⟨σ, hσ, hσ0, hστ, hτσ⟩ := existsInverseOfIsAutFixingZero j Q τ hC.2.1 hτ0
    have BK := fun δ0 (h : δ0 ∈ Δ) => exists_mem_deckSet_comp_taylorSubConstTuple_eq hFZ hH.big G β hH.jc ξ hξ g hC.1 hC.2.1 hτ0 hσ
      hσ0 hστ hτσ hC.2.2.1 hρ0 hρ hΔ δ0 h
    choose! Φ hΦΔ hΦ using BK
    have hfin := finite_of_isDeckSet hFZ hH.big G β hH.jc hρ0 hρ hΔ
    have hAτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := isAdmissibleSubst_of_isPolydiscAutomorphism hC.2.1 hτ0 hρ0
    have hAσ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ := isAdmissibleSubst_of_isPolydiscAutomorphism hσ hσ0 hρ0
    have hbD : ∀ δ0 ∈ Δ, ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ξ (taylorSubConstTuple G δ0 m)) := fun δ0 h m => by
      have h2 := (map_taylorSubConstTuple_sub_X_supNorm_le G δ0 ξ hξ ((hΔ δ0).1 h).2.1 m).1
      simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add h2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
    have hinj : Set.InjOn Φ Δ := fun δ0 h0 δ0' h0' he => by
      apply eq_of_map_taylorSubConstTuple_eq G ξ
      intro m
      apply eq_of_comp_eq_comp hAτ hAσ hρ0 hρ hστ (hbD δ0 h0 m) (hbD δ0' h0' m)
      rw [hΦ δ0 h0 m, hΦ δ0' h0' m, he]
    have hbij := (hfin.injOn_iff_bijOn_of_mapsTo (fun δ0 h0 => hΦΔ δ0 h0)).1 hinj
    rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨δ0, hδ0, hΦδ0⟩ := hbij.surjOn hδ
    refine ⟨_, ⟨δ0, hδ0, rfl⟩, fun m => ?_⟩
    have h3 := hΦ δ0 hδ0 m
    rw [hΦδ0, map_taylorSubConstTuple] at h3
    exact h3
  · by_cases hρ0 : 0 ≤ ρ
    swap
    · rintro _ ⟨δ, hδ, rfl⟩
      refine ⟨_, ⟨δ, hδ, rfl⟩, fun m => ?_⟩
      exfalso
      have h1 := ((hΔ δ).1 hδ).2.1 m
      linarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m)]
    obtain ⟨σ, hσ, hσ0, hστ, hτσ⟩ := existsInverseOfIsAutFixingZero j Q τ hC.2.1 hτ0
    rintro _ ⟨δ0, hδ0, rfl⟩
    obtain ⟨δ1, hδ1, heq⟩ := exists_mem_deckSet_comp_taylorSubConstTuple_eq hFZ hH.big G β hH.jc ξ hξ g hC.1 hC.2.1 hτ0 hσ
      hσ0 hστ hτσ hC.2.2.1 hρ0 hρ hΔ δ0 hδ0
    refine ⟨_, ⟨δ1, hδ1, rfl⟩, fun m => ?_⟩
    have h4 := heq m
    rw [map_taylorSubConstTuple] at h4
    exact h4

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
