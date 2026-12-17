import Desingularization.LogResolution.StableChartRefinement.CloseMoveLifting
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.TorusActionMonomialization
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open IntermediateField

universe u

namespace Desingularization.LogResolution.PushedBall

open Desingularization.LogResolution.LocalMonomialization

theorem existsPushedValuationWithFamilies_of_existsPushed (hT : Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ _ => TorusInvariantIsGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hQ : ExistsPushedValuation.{u}) (hF : ExistsPushedFamilies.{u}) : ExistsPushedValuationWithFamilies.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk κg K₀ j T hfin hind hall hvff hfull N a ha n FF htor nA ℓA X he hgrp M hM
  have hLocalMonomialization : HasLocalMonomialization κg (normValuation _) (adjoinTuple K₀ T) :=
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.hasLocalMonomialization_adjoinTuple_of_torusActions (hT k κ p hrk) hfin hind ha
      (fun i => (htor i).elim fun t ht => ⟨FF t, ht⟩) hall hfull
  obtain ⟨Y, hY1, hY2, hY3⟩ := hQ k κ p hrk κg (adjoinTuple K₀ T) N a n FF nA ℓA X hvff hLocalMonomialization ha he M hM
  obtain ⟨Z, hu, hr, hs, hc⟩ :=
    hF k κ p hrk κg K₀ j T hfin hind hall hvff hfull N a ha n FF htor nA ℓA X he hgrp Y hY1 hY2
  exact ⟨Z, by rw [hu, hr, hs, hc]; exact hY3⟩

theorem liftsCloseMovesOfFull_of_pushedJacobianBound (hJ : PushedJacobianBound.{u}) (hB : PushedBallLemmaOfMem.{u}) : LiftsCloseMovesOfFull.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk κg K hvff hLocalMonomialization N a ha n FF nA ℓA X Y Z _
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ)
  obtain ⟨e, d, τ, ν, hdual, hτ, hν, hτν, hE, hJmem, hJmono⟩ :=
    hJ k κ p hrk κg K hvff hLocalMonomialization N a ha n FF nA ℓA X (MonomialElements.toParameterData Y) Z.m Z.b Z.r Z.r_mem Z.gauss Z.Qb Z.Qb_Q
      Z.Qb_b Z.R₁ (fun f hf => ⟨(Z.above f hf).1, (Z.above f hf).2.2⟩) Z.mono.1 Z.mono.2 Z.A₁ Z.hA₁.1
      Z.hA₁.2 Z.den
  exact MonomialElements.liftsCloseMoves_of_jacobian_det_bound Z (hB k κ p hrk κg K hvff hLocalMonomialization N a ha n FF nA ℓA) e d τ ν hdual hτ hν hτν hE hJmem hJmono

end Desingularization.LogResolution.PushedBall
