import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartAxiomsAndMatchedTiltIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace LiftedIdealNormBounds
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement

theorem existsDescendedIdealNormPow_of_liftedIdealNormBounds (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (hFB : LiftedIdealNormBoundedByUniformizerPow p Λ kb) (hFC : LiftedIdealNormConstOnClosedBalls p Λ kb) (hCS : PartnersInClosedBall p Λ kb) (hPartnerNormEqTube : PartnerNormEqTubePartnerNorm p Λ kb)
    (hInv : ExistsHomogeneousTiltIdealWithSameNorm p Λ kb) : ExistsDescendedIdealNormPow p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy J hJ
  obtain ⟨hI, hJinv, hC, hball⟩ := hJ
  obtain ⟨e, s, φ, hBd⟩ := hstd.1
  obtain ⟨hB, hVar, hIΛ, -⟩ := chartAxioms_and_properties_of_hasWittBaseOver hstd.1
  have hAC : MonicPolynomialsHaveRoots Vp := hstd.2.2.2.2.2.2.1
  have hF1 : BoundedSeminormsArePullbacks Vp kb := hstd.2.2.2.2.1
  have hT := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.normFunctionTransfer_of_monicPolynomialsHaveRoots (V := Vp) (Λ := Λ) (κ := kb) (hB := hBd) (hAC := hAC) (hF1 := hF1)
  have hIX : IsCoherentIdeal yy.tiltData.T.F.X (liftIdeal yy J) := isCoherentIdeal_liftIdeal hB hVar hIΛ yy J hI
  have hCX := isCosupportedIn_liftIdeal hIΛ yy J hC
  obtain ⟨Mx, hPi⟩ := hFB O Vp red t KV F eqv V Tv r₀ om omD hstd yy J ⟨hI, hJinv, hC, hball⟩
  have hBall := hFC O Vp red t KV F eqv V Tv r₀ om omD hstd yy J ⟨hI, hJinv, hC, hball⟩
  haveI : FaithfulSMul kb yy.tiltData.Kb :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap kb yy.tiltData.Kb).injective
  classical
  let G : UntiltPoint Vp Λ yy.tiltData.Kh t → ℝ := fun P => untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) P
  let Gb : TiltPoint Vp kb yy.tiltData.Kb → ℝ := fun τ => if h : ∃ P, yy.tiltData.T.Corresponds P τ then G h.choose else 0
  have hGb : ∀ P τ, yy.tiltData.T.Corresponds P τ → Gb τ = G P := by
    intro P τ h
    have hex : ∃ P, yy.tiltData.T.Corresponds P τ := ⟨P, h⟩
    simp only [Gb, dif_pos hex]
    obtain ⟨r, hr, hb⟩ := hCS O Vp red t KV F eqv V Tv r₀ om omD hstd yy _ P τ hex.choose_spec h
    exact (hBall _ _ r hr hb).symm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hAA, -, hXA, hAAb, -, hXAb, -⟩ := yy.tiltData.clauses
  have hXo : IsOpenSubspace yy.tiltData.T.F.X yy.tiltData.T.F.X := by
    rw [hXA]; exact ⟨subset_rfl, fun R hR => ⟨_, hAA, hR, subset_rfl⟩⟩
  have hXbo : IsOpenSubspace yy.tiltData.T.Fb.X yy.tiltData.T.Fb.X := by
    rw [hXAb]; exact ⟨subset_rfl, fun R hR => ⟨_, hAAb, hR, subset_rfl⟩⟩
  have hOC : yy.tiltData.T.OpensCorrespond yy.tiltData.T.F.X yy.tiltData.T.Fb.X :=
    ⟨hXo, hXbo, fun _ _ _ _ _ hR hRb => ⟨fun _ => hRb.1, fun _ => hR.1⟩⟩
  have hQU : yy.tiltData.T.IsRationalIdealNormOnFrame yy.tiltData.T.F.X G :=
    ⟨1, liftIdeal yy J, one_pos, hIX, hCX, fun P w hO _ => by rw [pow_one]; exact untiltIdealNorm_eq_idealNorm_of_liesOver hO _ _⟩
  obtain ⟨d, Jb, hd, hJbI, hJbC, hQ⟩ :=
    (hT hAC yy.tiltData.Kh yy.tiltData.Kb (j + yy.tiltData.r) yy.tiltData.T yy.tiltData.T.F.X yy.tiltData.T.Fb.X G Gb Mx hOC hGb hPi hBall).1 hQU
  have hmatch : ∀ (P : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb), yy.tiltData.T.Corresponds P τ →
      τ.LiesOver wb → untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) P ^ d = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Jb wb := by
    intro P τ wb h hO
    obtain ⟨P₁, τ₁, wb₁, h₁, hO₁, ht₁, heq, r, hr, hb⟩ :=
      hPartnerNormEqTube O Vp red t KV F eqv V Tv r₀ om omD hstd yy Jb hJbI P τ wb h hO
    rw [← heq, ← hQ τ₁ wb₁ hO₁ ht₁, hGb P₁ τ₁ h₁]
    exact congrArg (· ^ d) (hBall P P₁ r hr hb).symm
  obtain ⟨Jb', h1, h2, h3, h4⟩ :=
    hInv O Vp red t KV F eqv V Tv r₀ om omD hstd yy J hI hJinv hC d Jb hJbI hJbC hmatch
  refine ⟨d, Jb', hd, h1, h2, h3, fun P τ h => ?_⟩
  obtain ⟨wb, hwb⟩ := exists_liesOver_of_corresponds _ h
  rw [idealNorm_tiltPoint_eq_of_liesOver hwb, h4]
  exact hmatch P τ wb h hwb

end LiftedIdealNormBounds
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
