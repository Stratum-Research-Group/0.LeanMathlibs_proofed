import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.TiltChartPieceGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartTransport
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedTranslation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousTauDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.WeightedPieces
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.TiltChartHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.TiltChartGrading in
theorem existsGradingOfChartAlgebra (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.ExistsGradingOfChartAlgebra Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V L τ hN hek hp hG hΛ hH0 hghb hτE hT0 hADD
  obtain ⟨pr, ε, hpr, hTr, hh, prh, hprh, htau⟩ := hτE
  obtain ⟨τ0, hτ0h, hprh', hT0', hADD', hfx⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.exists_chart_transport L.CoordAlgebra (TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched) L.tauData.cB.n ε.symm τ
  obtain ⟨prh0, hprh0, htau0⟩ := hprh'
  have := LocalTranslationGrading.gradedMonoid_of_gradedRing_quotient_pow L.tauData.𝒢.𝒜 L.tauData.c.C.completionIdeal L.tauData.𝒢.graded L.tauData.𝒢.closed
  have hmapcomp : ∀ x : MvPolynomial (Fin L.tauData.cB.n) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorsorCoordRing p L.tauData.c.C L.doubleChart.P.numUnmatched),
      MvPolynomial.map ε.symm.toRingHom (MvPolynomial.map (ε.toRingHom.comp pr) x) = MvPolynomial.map pr x := by
    have hc : ε.symm.toRingHom.comp (ε.toRingHom.comp pr) = pr := RingHom.ext fun y => by simp
    intro x
    simp only [MvPolynomial.map_map, hc]
  have hdesc : IsDescent p pr L.tauData.τL τ0 := by
    refine ⟨hτ0h.trans ((congrArg (MvPolynomial.map ε.symm.toRingHom) hh).trans (hmapcomp _)), prh0.comp prh, ?_,
      fun e => ?_⟩
    · refine RingHom.ext fun x => ?_
      have h1 := RingHom.congr_fun hprh x
      have h2 := RingHom.congr_fun hprh0 (MvPolynomial.map (ε.toRingHom.comp pr) x)
      simp only [RingHom.comp_apply] at h1 h2 ⊢
      exact (congrArg prh0 h1).trans (h2.trans (congrArg _ (hmapcomp x)))
    · exact (congrArg τ0.tau (ε.symm_apply_apply (pr e)).symm).trans ((htau0 _).trans (congrArg prh0 (htau e)))
  have hLH := isGraded_translationOfNaturalChart Λ K₀ KV p kb red t F₀ N X' V O Vp L.doubleChart.P.numUnmatched L.doubleChart.R0 L.tauData hΛ hN hH0 (Fin (l + TD.r) → ℤ)
    (extendWeightAddMonoidHom l TD.r) (extendedVariableWeight L)
  have hTH : IsHomogeneousExpansionOnUsedCoords p L.tauData.c.C L.doubleChart.P.numUnmatched L.tauData.𝒢.𝒜 (extendWeightAddMonoidHom l TD.r) (variableWeight L ∘ variableEquiv L) τ0 :=
    tauDescentHomogeneous p _ _ _ _ _ L.tauData.c.C L.doubleChart.P.numUnmatched L.tauData.𝒢.𝒜 (extendWeightAddMonoidHom l TD.r) (extendedVariableWeight L) (variableWeight L ∘ variableEquiv L) L.tauData.τL pr τ0
      (fun i => by simp only [extendedVariableWeight, Sum.elim_inl, dif_pos i.2, Function.comp_apply]) (fun e => rfl) hpr hdesc hLH
  obtain ⟨h'0, hcc, hw0, hinv⟩ := invertible_of_weightZero_cofactor p _ _ _ _ _ L.tauData.c.C L.doubleChart.P.numUnmatched L.tauData.𝒢.𝒜 (extendWeightAddMonoidHom l TD.r)
    (variableWeight L ∘ variableEquiv L) τ0 (hT0' hT0) (hADD' hADD) hTH
  obtain ⟨hone, hmul⟩ := weightedPiece_mul_mem_graded p _ _ _ _ L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched L.tauData.𝒢.𝒜 (extendWeightAddMonoidHom l TD.r) (variableWeight L ∘ variableEquiv L)
  refine ⟨fun w => ε '' (weightSubgroup p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched L.tauData.𝒢.𝒜 (extendWeightAddMonoidHom l TD.r) (variableWeight L ∘ variableEquiv L) w : Set _),
    MvPolynomial.map ε.toRingHom h'0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isGradingBySubsets_tiltChartPiece L
  · refine ⟨⟨1, hone, map_one ε⟩, fun _ => ⟨0, zero_mem _, map_zero ε⟩, ?_, ?_⟩
    · rintro a b _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x * y, hmul _ _ x y hx hy, map_mul ε x y⟩
    · rintro a _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x + y, add_mem hx hy, map_add ε x y⟩
  · rintro w _ ⟨y, hy, rfl⟩
    exact exists_mem_tiltChartPiece_quotient_eq L hG hghb ε hTr w y hy
  · intro d
    rw [← map_localizingPoly_eq ε τ τ0 hτ0h, MvPolynomial.coeff_map]
    exact ⟨_, hTH.1 d, rfl⟩
  · rintro w _ ⟨y, hy, rfl⟩
    obtain ⟨m, P, hPc, hP⟩ := hTH.2 w y hy
    exact ⟨m, MvPolynomial.map ε.toRingHom P, fun d => by rw [MvPolynomial.coeff_map]; exact ⟨_, hPc d, rfl⟩,
      map_mul_localizingPoly_pow_eq_map ε τ τ0 hτ0h prh0 hprh0 htau0 y m P hP⟩
  · rw [MvPolynomial.constantCoeff_map, hcc, map_one]
  · intro d
    rw [MvPolynomial.coeff_map]
    exact ⟨_, hw0 d, rfl⟩
  · exact existsSignInvolution_map ε τ τ0 hτ0h prh0 hprh0 htau0 h'0 hinv
  · exact exists_theta_mem_image_weightSubgroup L ε hTr

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
