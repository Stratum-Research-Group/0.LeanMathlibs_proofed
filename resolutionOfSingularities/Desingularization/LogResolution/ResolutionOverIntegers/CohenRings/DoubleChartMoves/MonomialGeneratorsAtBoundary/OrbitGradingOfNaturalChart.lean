import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitNaturalData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitNaturalDataExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase weightIdeal)

universe u

theorem existsOrbitGradedAtBoundary_of_existsOrbitNaturalData (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hG : ∀ {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K'] [IsScalarTower Λ K K']
      {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N j : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}
      (D : NaturalChartAtPoint p F₀ N X' V R) (M₀ : ℕ), OrbitNaturalData p D M₀ → Nonempty (OrbitGradedQuotient p D M₀))
    (hO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsOrbitAdaptedChart Λ p κ red s t φ) (hN : ExistsOrbitNaturalData Λ p κ red s t φ) :
    ExistsOrbitGradedAtBoundary Λ p κ red s t φ := by
  classical
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N j X' V r hT hr hinv hpc O _ _ _ Vp hAC hBoundedSeminormsArePullbacks hStd R hRV h1
  have : IsNoetherianRing Λ := hW.noeth
  have hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing Λ
  obtain ⟨hsnc, -, -, W, hWm, hVW⟩ := id hStd
  let F' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K' (j + 1) p t :=
    { toEquivariantBoundaryVariety := X'.F, pe := X'.pEq.trans F₀.pe, algebraMap_mem_boundaryIdeal := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase hBase F₀.algebraMap_mem_boundaryIdeal X',
      pinv := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase hBase F₀.pinv X' }
  obtain ⟨x, D₀, hx, hxR, had, -⟩ :=
    hO hW K' j F' W V R r hWm hVW hinv hr hpc hRV (hsnc R hRV) h1 ∅ (by simp)
  obtain ⟨D, hD⟩ := hN hW K K' F₀ N X' V r hT hr hinv hpc O Vp hAC hBoundedSeminormsArePullbacks hStd
    R hRV h1 x D₀ hx hxR had
  exact ⟨D, fun M₀ hM => (hD M₀ hM).elim fun d => hG D M₀ d⟩

theorem existsOrbitNaturalData_of_existsOrbitAdaptedNaturalChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hNA : ExistsOrbitAdaptedNaturalChart Λ p κ red s t φ) : ExistsOrbitNaturalData Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N j X' V r hT hr hinv hpc O _ _ _ Vp hAC hBoundedSeminormsArePullbacks hStd R hRV h1 x D₀ hx hxR had
  obtain ⟨D, xsR, hD⟩ := hNA hW K K' F₀ N X' V r hT hr hinv hpc O Vp hAC hBoundedSeminormsArePullbacks hStd R hRV h1 x D₀ hx hxR had
  exact ⟨D, fun M₀ hM => nonempty_orbitNaturalData p D xsR hxR hD M₀ hM⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
