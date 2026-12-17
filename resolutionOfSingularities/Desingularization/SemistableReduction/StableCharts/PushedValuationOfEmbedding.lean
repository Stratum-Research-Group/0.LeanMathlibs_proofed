import Desingularization.SemistableReduction.StableCharts.BallLiftingJacobianDeterminant
import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
import Desingularization.SemistableReduction.EquivariantFamilies.HenselianValueArithmetic
open IntermediateField
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization

theorem existsPushedValuation_of_existsPushedEmbedding (hT : Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ _ => TorusInvariantGaussAndLocalMonomialization k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hQ : ExistsPushedEmbedding.{u}) (hF : ExtendsPushedEmbeddingToFamilies.{u}) : ExistsPushedValuation.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk K₀ j T hfin hind hall hvff hfull N a ha n FF htor nA ℓA X he hgrp M hM
  have hK₀ : HasLocalMonomialization (normValuation _) K₀ := by
    have h0 := hall K₀.val
    rwa [IntermediateField.fieldRange_val] at h0
  have hLocalMonomialization : HasLocalMonomialization (normValuation _) (adjoinTuple K₀ T) :=
    (hT k κ p hrk K₀ j T N a hfin hind ha (fun i => (htor i).elim fun t ht => ⟨FF t, ht⟩)).2 hK₀
  obtain ⟨Y, hY1, hY2, hY3⟩ := hQ k κ p hrk (adjoinTuple K₀ T) N a n FF nA ℓA X hvff hLocalMonomialization ha he M hM
  obtain ⟨Z, hu, hr, hs, hc⟩ :=
    hF k κ p hrk K₀ j T hfin hind hall hvff hfull N a ha n FF htor nA ℓA X he hgrp Y hY1 hY2
  exact ⟨Z, by rw [hu, hr, hs, hc]; exact hY3⟩

theorem laterBallLifting_of_jacobianBound (hJ : JacobianBound.{u}) (hB : BallLemmaAcrossValuations.{u}) : LaterBallLifting.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk K hvff hLocalMonomialization N a ha n FF nA ℓA X Y Z _
  obtain ⟨e, d, τ, ν, hdual, hτ, hν, hτν, hE, hJmem, hJmono⟩ :=
    hJ k κ p hrk K hvff hLocalMonomialization N a ha n FF nA ℓA X (MonomialElements.toBaseData Y) Z.m Z.b Z.r Z.r_mem Z.gauss Z.Qb Z.Qb_Q
      Z.Qb_b Z.R₁ (fun f hf => ⟨(Z.above f hf).1, (Z.above f hf).2.2⟩) Z.mono.1 Z.mono.2 Z.A₁ Z.hA₁.1
      Z.hA₁.2 Z.den
  exact MonomialElements.hasBallLifting_of_jacobian_det Z (hB k κ p hrk K hvff hLocalMonomialization N a ha n FF nA ℓA) e d τ ν hdual hτ hν hτν hE hJmem hJmono

end Desingularization.SemistableReduction.FormalFlows
