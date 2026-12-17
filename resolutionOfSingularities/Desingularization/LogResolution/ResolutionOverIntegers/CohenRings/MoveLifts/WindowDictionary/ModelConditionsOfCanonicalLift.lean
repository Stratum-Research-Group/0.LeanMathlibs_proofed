import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltLiftingAndDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.UnitIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace TiltIdealCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.IdealNormDomination

theorem modelNorm_of_canonical (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hQ : SncPrincipalIffLiftSncPrincipal p Λ kb) (hC : ExistsCanonicalLiftInBoundaryTube p Λ kb)
    (hP : LiftIdealPowNormEq p Λ kb) : TiltIdealNormEqPow p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy L hL D Lb hD hM hPo P P' τ hPz h1 h3 wb hwb
  obtain ⟨P₀, w, h1', h3', hpts, hov, htz⟩ :=
    hC O Vp red t KV F eqv V Tv r₀ om hstd yy P P' τ hPz h1 h3 ⟨wb, hwb⟩
  have hH1 := hM.2.2.2.2.2 P₀ τ w wb h3' hov hwb htz
  have hq := (hQ O Vp red t KV F eqv V Tv r₀ om hstd yy L L hL hL P P₀ hPz h1' ⟨τ, h3'⟩ hpts).1
  rw [← hH1, hP O Vp red t KV F eqv V Tv r₀ om hstd yy L hL D w htz,
    ← unitNorm_eq_normAtPoint hov, hq]

theorem modelBall_of_canonical (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hQ : ConstOnDiscIffLiftConstOnDisc p Λ kb) (hC : ExistsCanonicalLiftInBoundaryTube p Λ kb)
    (hH : LiftConstOnDiscIffTiltNormConst p Λ kb) : ConstOnDiscIffTiltNormConst p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I J hI hJ D₁ D₂ Ib Jb hD₁ hD₂ hM₁ hP₁ hInv₁
    hM₂ hP₂ hInv₂ P P' τ hPz h1 h3 hk hsnc
  obtain ⟨P₀, w, h1', h3', hpts, -, -⟩ :=
    hC O Vp red t KV F eqv V Tv r₀ om hstd yy P P' τ hPz h1 h3 hk
  obtain ⟨hRb, hiff⟩ := hH O Vp red t KV F eqv V Tv r₀ om hstd yy I J hI hJ D₁ D₂ Ib Jb hD₁ hD₂ hM₁ hP₁ hInv₁
    hM₂ hP₂ hInv₂ P P₀ τ hPz h1' h3' hk hpts hsnc
  exact ⟨hRb,
    (hQ O Vp red t KV F eqv V Tv r₀ om hstd yy I J hI hJ P P₀ hPz h1' ⟨τ, h3'⟩ hpts hsnc).trans hiff⟩

theorem modelSnc_of_canonical (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hQ : SncPrincipalIffLiftSncPrincipal p Λ kb) (hC : ExistsCanonicalLiftInBoundaryTube p Λ kb)
    (hH : LiftSncPrincipalIffTiltSncPrincipal p Λ kb) : SncPrincipalIffTiltSncPrincipal p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I J hI hJ D₁ D₂ Ib Jb hD₁ hD₂ hM₁ hP₁ hInv₁
    hM₂ hP₂ hInv₂ P P' τ hPz h1 h3 hk
  obtain ⟨P₀, w, h1', h3', hpts, -, -⟩ :=
    hC O Vp red t KV F eqv V Tv r₀ om hstd yy P P' τ hPz h1 h3 hk
  exact (hQ O Vp red t KV F eqv V Tv r₀ om hstd yy I J hI hJ P P₀ hPz h1' ⟨τ, h3'⟩ hpts).2.trans
    (hH O Vp red t KV F eqv V Tv r₀ om hstd yy I J hI hJ D₁ D₂ Ib Jb hD₁ hD₂ hM₁ hP₁ hInv₁
      hM₂ hP₂ hInv₂ P P₀ τ hPz h1' h3' hk hpts)

theorem modelToBall_of_norm_snc (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hU : ExistsMatchedTiltIdealOfStable p Λ kb) (hN : TiltIdealNormEqPow p Λ kb)
    (hS : SncPrincipalIffTiltSncPrincipal p Λ kb) : ExistsTiltIdealsMatchingStable p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I J hI hJ
  obtain ⟨D₁, Ib, hD₁, hM₁, hP₁, hInv₁⟩ := hU O Vp red t KV F eqv V Tv r₀ om hstd yy I hI
  obtain ⟨D₂, Jb, hD₂, hM₂, hP₂, hInv₂⟩ := hU O Vp red t KV F eqv V Tv r₀ om hstd yy J hJ
  refine ⟨Ib, Jb, D₁, D₂, hD₁, hD₂, ?_, ?_⟩
  · rintro Wb (rfl | rfl)
    · exact ⟨hM₁.2.2.2.1, hInv₁, hM₁.2.2.2.2.1⟩
    · exact ⟨hM₂.2.2.2.1, hInv₂, hM₂.2.2.2.2.1⟩
  · intro P P' τ hP h1 h3 hk
    obtain ⟨wb, hwb⟩ := id hk
    refine ⟨?_, ?_, hS O Vp red t KV F eqv V Tv r₀ om hstd yy I J hI hJ D₁ D₂ Ib Jb hD₁ hD₂ hM₁ hP₁ hInv₁
      hM₂ hP₂ hInv₂ P P' τ hP h1 h3 hk⟩
    · rw [tiltNorm_eq_normAtPoint hwb]
      exact hN O Vp red t KV F eqv V Tv r₀ om hstd yy I hI D₁ Ib hD₁ hM₁ hP₁ P P' τ hP h1 h3 wb hwb
    · rw [tiltNorm_eq_normAtPoint hwb]
      exact hN O Vp red t KV F eqv V Tv r₀ om hstd yy J hJ D₂ Jb hD₂ hM₂ hP₂ P P' τ hP h1 h3 wb hwb

theorem ballTransfer_of_ballNorm (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hU : ExistsMatchedTiltIdealOfStable p Λ kb) (hPb : TiltNormConstIffDominated p Λ kb)
    (hN : TiltIdealNormEqPow p Λ kb) (hB : ConstOnDiscIffTiltNormConst p Λ kb) (h0 : TiltNormEqAndSncPrincipalIff p Λ kb) (hq : ProjIdealIsAdmissible p Λ kb) : ConstOnBallIffDominatedAdmissible p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I J hI hJ
  obtain ⟨D₁, Ib, hD₁, hM₁, hP₁, hInv₁⟩ := hU O Vp red t KV F eqv V Tv r₀ om hstd yy I hI
  obtain ⟨D₂, Jb, hD₂, hM₂, hP₂, hInv₂⟩ := hU O Vp red t KV F eqv V Tv r₀ om hstd yy J hJ
  have hIi := hM₁.2.2.2.1
  have hIc := hM₁.2.2.2.2.1
  have hJi := hM₂.2.2.2.1
  have hJc := hM₂.2.2.2.2.1
  have hmatch : ∀ (L : IdealSheaf Λ KV) (D : ℕ) (Lb : IdealSheaf kb yy.tiltData.Kb), IsMonomialRadiusStable F om V Tv V L → 1 ≤ D →
      yy.tiltData.T.IsMatchedIdealPair yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy L) D) Lb → yy.tiltData.T.IsConstantOnPolydiscs yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy L) D) Lb →
      IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V L (prodPullbackIdeal yy Lb) := by
    intro L D Lb hL hD hM hP
    refine ⟨D, 1, hD, le_rfl, fun ζ P h => ?_⟩
    obtain ⟨z, P', τ, wb, hζ, hPz, hz, h1, h2, h3, hwb⟩ := exists_chain_of_lies yy h
    rw [pow_one, (h0 O Vp red t KV F eqv V Tv r₀ om hstd yy Lb Lb hM.2.2.2.1 hM.2.2.2.2.1 hM.2.2.2.1
      hM.2.2.2.2.1 ζ z τ hζ hz h2).1 wb hwb]
    exact hN O Vp red t KV F eqv V Tv r₀ om hstd yy L hL D Lb hD hM hP P P' τ hPz h1 h3 wb hwb
  refine ⟨prodPullbackIdeal yy Ib, prodPullbackIdeal yy Jb, hq O Vp red t KV F eqv V Tv r₀ om hstd yy Ib hIi hInv₁ hIc,
    hq O Vp red t KV F eqv V Tv r₀ om hstd yy Jb hJi hInv₂ hJc,
    hmatch I D₁ Ib hI hD₁ hM₁ hP₁, hmatch J D₂ Jb hJ hD₂ hM₂ hP₂, ?_⟩
  intro ζ P h hsnc
  obtain ⟨z, P', τ, wb, hζ, hPz, hz, h1, h2, h3, hwb⟩ := exists_chain_of_lies yy h
  obtain ⟨hRb, hiff⟩ := hB O Vp red t KV F eqv V Tv r₀ om hstd yy I J hI hJ D₁ D₂ Ib Jb hD₁ hD₂ hM₁ hP₁ hInv₁
    hM₂ hP₂ hInv₂ P P' τ hPz h1 h3 ⟨wb, hwb⟩ hsnc
  exact hiff.trans (hPb O Vp red t KV F eqv V Tv r₀ om hstd yy Ib Jb hIi hIc hJi hJc ζ z τ hζ hz h2 hRb)

theorem ballToTilt_of_primeQuotientIdeal (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hB : TiltNormEqAndSncPrincipalIff p Λ kb)
    (hq : ProjIdealIsAdmissible p Λ kb) : ExistsAdmissibleIdealsMatchingTilt p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy Ib Jb hW
  obtain ⟨hI1, hI2, hI3⟩ := hW Ib (Or.inl rfl)
  obtain ⟨hJ1, hJ2, hJ3⟩ := hW Jb (Or.inr rfl)
  refine ⟨prodPullbackIdeal yy Ib, prodPullbackIdeal yy Jb, hq O Vp red t KV F eqv V Tv r₀ om hstd yy Ib hI1 hI2 hI3,
    hq O Vp red t KV F eqv V Tv r₀ om hstd yy Jb hJ1 hJ2 hJ3, ?_⟩
  intro z ζ τ hζ hz hτ
  have hov := over_restrictPoint yy.ib hz hτ
  obtain ⟨hn, hiff⟩ := hB O Vp red t KV F eqv V Tv r₀ om hstd yy Ib Jb hI1 hI3 hJ1 hJ3 ζ z τ hζ hz hτ
  obtain ⟨hnJ, -⟩ := hB O Vp red t KV F eqv V Tv r₀ om hstd yy Jb Jb hJ1 hJ3 hJ1 hJ3 ζ z τ hζ hz hτ
  refine ⟨by rw [hn _ hov, tiltNorm_eq_normAtPoint hov], by rw [hnJ _ hov, tiltNorm_eq_normAtPoint hov], ?_⟩
  refine Iff.trans ?_ hiff
  unfold IsSncPrincipalOnTilt
  constructor
  · rintro ⟨Rb, hRb, ht, hs, hp⟩
    exact ⟨Rb, (tiltCenter_iff hov _ _).2 ⟨hRb, ht⟩, hs, hp⟩
  · rintro ⟨Rb, hc, hs, hp⟩
    obtain ⟨hRb, ht⟩ := (tiltCenter_iff hov _ _).1 hc
    exact ⟨Rb, hRb, ht, hs, hp⟩

theorem existsUnder_of_pointOver (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hT : ExistsTiltPointOverBoundaryTube p Λ kb) :
    HasUntiltPointUnderBoundaryCenter p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy w hw R hR hc h1
  have hwZ : w ∈ yy.A.F.tube {R | R ∈ yy.A.F.X ∧ (1 : yy.A.K) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π R} :=
    ⟨hw.1, hw.2.1, R, ⟨hR, h1⟩, hc⟩
  obtain ⟨z, hz⟩ := hT O Vp red t KV F eqv V Tv r₀ om hstd yy w hwZ
  let z' : TubeTiltPoint Vp yy.A := ⟨z, w, hwZ, hz⟩
  obtain ⟨P, hP⟩ := yy.dict.ex_under z'
  exact ⟨P.1, hw, P.2, z', hz, hP⟩

theorem tiltAtOne (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : OneIdealIsStable p Λ kb :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ yy => ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.seeingCenterLogBlowupProperties kb).1.st yy.A).1

end TiltIdealCorrespondence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
