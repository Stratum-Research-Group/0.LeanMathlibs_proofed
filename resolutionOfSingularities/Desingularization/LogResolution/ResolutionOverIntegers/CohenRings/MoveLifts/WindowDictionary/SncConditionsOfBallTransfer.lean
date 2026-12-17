import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ModelConditionsOfCanonicalLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace TiltIdealCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.IdealNormDomination

theorem sncPrincipalIffAdmissibleSnc_of_modelToBall (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hVB : ExistsTiltIdealsMatchingStable p Λ kb) (hBY : ExistsAdmissibleIdealsMatchingTilt p Λ kb) :
    SncPrincipalIffAdmissibleSnc p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I J hI hJ
  obtain ⟨Ib, Jb, D₁, D₂, hD₁, hD₂, hW, hVB'⟩ := hVB O Vp red t KV F eqv V Tv r₀ om hstd yy I J hI hJ
  obtain ⟨I₀, J₀, hI₀, hJ₀, hBY'⟩ := hBY O Vp red t KV F eqv V Tv r₀ om hstd yy Ib Jb hW
  have key : ∀ ζ P, SeminormPointLiesOver yy ζ P → ∃ (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : TiltPoint Vp kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V ∧
      UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P ∧ yy.tiltData.T.toCompletionTiltPair.Corresponds P' τ ∧ (∃ wb : LocalSeminorm kb yy.tiltData.Kb, τ.LiesOver wb) ∧
      (yy.A.idealNorm I₀ ζ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement.idealNorm yy.tiltData.T.Fb.X Ib τ ∧ yy.A.idealNorm J₀ ζ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement.idealNorm yy.tiltData.T.Fb.X Jb τ ∧
        (IsSncPrincipalOnTilt yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π Ib Jb τ ↔ IsSncPrincipalOnModel yy.A I₀ J₀ ζ)) := by
    rintro ζ P ⟨hζ, hP, z, hz, hl⟩
    obtain ⟨P', τ, h1, h2, h3⟩ := (yy.lies_eq z ⟨P, hP⟩).1 hl
    exact ⟨P', τ, hP, h1, h3, ⟨_, over_restrictPoint yy.ib hz h2⟩, hBY' z ζ τ hζ hz h2⟩
  refine ⟨I₀, J₀, hI₀, hJ₀, ⟨D₁, 1, hD₁, le_rfl, ?_⟩, ⟨D₂, 1, hD₂, le_rfl, ?_⟩, ?_⟩
  · intro ζ P h
    obtain ⟨P', τ, hP, h1, h3, hk, hn, -, -⟩ := key ζ P h
    rw [pow_one, hn]; exact (hVB' P P' τ hP h1 h3 hk).1
  · intro ζ P h
    obtain ⟨P', τ, hP, h1, h3, hk, -, hn, -⟩ := key ζ P h
    rw [pow_one, hn]; exact (hVB' P P' τ hP h1 h3 hk).2.1
  · intro ζ P h
    obtain ⟨P', τ, hP, h1, h3, hk, -, -, hiff⟩ := key ζ P h
    exact (hVB' P P' τ hP h1 h3 hk).2.2.trans hiff

theorem sncConditionIffOfNormPowEq_of_principalPow (kb : Type u) [Field kb] (hN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.NormalizedBlowupEqOfNormPowEq kb) (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.IsPrincipalPullbackIffOfNormPowEq kb) : SncConditionIffOfNormPowEq kb := by
  intro A I₁ I₂ J₁ J₂ a b c d h₁ h₂ g₁ g₂ ha hb hc hd hI hJ w _
  have hn := hN A I₁ I₂ a b h₁ h₂ ha hb hI
  constructor
  · rintro ⟨R', ⟨hR', hc'⟩, hs, hp⟩
    exact ⟨R', ⟨hn ▸ hR', hc'⟩, hs, (hP A J₁ J₂ c d g₁ g₂ hc hd hJ I₁ h₁ R' hR' hs).1 hp⟩
  · rintro ⟨R', ⟨hR', hc'⟩, hs, hp⟩
    exact ⟨R', ⟨hn ▸ hR', hc'⟩, hs, (hP A J₁ J₂ c d g₁ g₂ hc hd hJ I₂ h₂ R' hR' hs).2 hp⟩

theorem tiltSnc_of_sncPrincipalIffAdmissibleSnc (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hT : SncPrincipalIffAdmissibleSnc p Λ kb) (hE : HasUntiltPointUnderBoundaryCenter p Λ kb)
    (hInv : SncConditionIffOfNormPowEq kb) : HasSncPrincipalIffTiltCenterSncPrincipal p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I J I' J' hI hJ hI' hJ' hmI hmJ ζ P hl
  obtain ⟨I₀, J₀, hI₀, hJ₀, hmI₀, hmJ₀, hiff⟩ := hT O Vp red t KV F eqv V Tv r₀ om hstd yy I J hI hJ
  have htube : ∀ (I₁ I₂ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), yy.A.F.IsAdmissibleIdeal yy.A.space I₁ → yy.A.F.IsAdmissibleIdeal yy.A.space I₂ → ∀ a b : ℕ,
      (∀ ζ P, SeminormPointLiesOver yy ζ P → yy.A.idealNorm I₁ ζ ^ a = yy.A.idealNorm I₂ ζ ^ b) →
      ∀ w ∈ yy.A.F.tube yy.A.space, yy.A.idealNorm I₁ w ^ a = yy.A.idealNorm I₂ w ^ b := by
    intro I₁ I₂ h₁ h₂ a b hab w hw
    by_cases hz : ∃ R ∈ yy.A.space, w.HasCenterOn R ∧ (1 : yy.A.K) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π R
    · obtain ⟨R, hR, hc, h1⟩ := hz
      obtain ⟨P', hP'⟩ := hE O Vp red t KV F eqv V Tv r₀ om hstd yy w hw R hR hc h1
      exact hab w P' hP'
    · obtain ⟨-, -, R, hR, hc⟩ := hw
      have h1 : (1 : yy.A.K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π R := by
        by_contra h; exact hz ⟨R, hR, hc, h⟩
      rw [idealNorm_eq_one_of_one_mem_pullback yy.A I₁ h₁ w R hR hc h1, idealNorm_eq_one_of_one_mem_pullback yy.A I₂ h₂ w R hR hc h1, one_pow, one_pow]
  have hpow : ∀ (K₀ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K) (K₁ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K) (L : IdealSheaf Λ KV),
      IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V L K₀ → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V L K₁ →
      ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ ∀ ζ P, SeminormPointLiesOver yy ζ P → yy.A.idealNorm K₀ ζ ^ a = yy.A.idealNorm K₁ ζ ^ b := by
    rintro K₀ K₁ L ⟨D₀, E₀, hD₀, hE₀, h₀⟩ ⟨D₁, E₁, hD₁, hE₁, h₁⟩
    refine ⟨E₀ * D₁, E₁ * D₀, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), fun ζ P h => ?_⟩
    rw [pow_mul, pow_mul, h₀ ζ P h, h₁ ζ P h, ← pow_mul, ← pow_mul, Nat.mul_comm D₀ D₁]
  obtain ⟨a, b, ha, hb, hab⟩ := hpow I₀ I' I hmI₀ hmI
  obtain ⟨c, d, hc, hd, hcd⟩ := hpow J₀ J' J hmJ₀ hmJ
  exact (hiff ζ P hl).trans (hInv yy.A I₀ I' J₀ J' a b c d hI₀ hI'.1 hJ₀ hJ'.1 ha hb hc hd
    (htube I₀ I' hI₀ hI'.1 a b hab) (htube J₀ J' hJ₀ hJ'.1 c d hcd) ζ hl.1)

theorem tiltBallIff_of_ballTransfer (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hT : ConstOnBallIffDominatedAdmissible p Λ kb) (hE : HasUntiltPointUnderBoundaryCenter p Λ kb)
    (hN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.NormalizedBlowupEqOfNormPowEq kb) (hS : DominatedIffOfNormPowEq kb) : ConstOnBallIffDominated p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I J I' J' hI hJ hI' hJ' hmI hmJ ζ P hl hsnc
  obtain ⟨I₀, J₀, hI₀, hJ₀, hmI₀, hmJ₀, hiff⟩ := hT O Vp red t KV F eqv V Tv r₀ om hstd yy I J hI hJ
  have htube : ∀ (I₁ I₂ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), yy.A.F.IsAdmissibleIdeal yy.A.space I₁ → yy.A.F.IsAdmissibleIdeal yy.A.space I₂ → ∀ a b : ℕ,
      (∀ ζ P, SeminormPointLiesOver yy ζ P → yy.A.idealNorm I₁ ζ ^ a = yy.A.idealNorm I₂ ζ ^ b) →
      ∀ w ∈ yy.A.F.tube yy.A.space, yy.A.idealNorm I₁ w ^ a = yy.A.idealNorm I₂ w ^ b := by
    intro I₁ I₂ h₁ h₂ a b hab w hw
    by_cases hz : ∃ R ∈ yy.A.space, w.HasCenterOn R ∧ (1 : yy.A.K) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π R
    · obtain ⟨R, hR, hc, h1⟩ := hz
      obtain ⟨P', hP'⟩ := hE O Vp red t KV F eqv V Tv r₀ om hstd yy w hw R hR hc h1
      exact hab w P' hP'
    · obtain ⟨-, -, R, hR, hc⟩ := hw
      have h1 : (1 : yy.A.K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π R := by
        by_contra h; exact hz ⟨R, hR, hc, h⟩
      rw [idealNorm_eq_one_of_one_mem_pullback yy.A I₁ h₁ w R hR hc h1, idealNorm_eq_one_of_one_mem_pullback yy.A I₂ h₂ w R hR hc h1, one_pow, one_pow]
  have hpow : ∀ (K₀ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K) (K₁ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K) (L : IdealSheaf Λ KV),
      IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V L K₀ → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V L K₁ →
      ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ ∀ ζ P, SeminormPointLiesOver yy ζ P → yy.A.idealNorm K₀ ζ ^ a = yy.A.idealNorm K₁ ζ ^ b := by
    rintro K₀ K₁ L ⟨D₀, E₀, hD₀, hE₀, h₀⟩ ⟨D₁, E₁, hD₁, hE₁, h₁⟩
    refine ⟨E₀ * D₁, E₁ * D₀, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), fun ζ P h => ?_⟩
    rw [pow_mul, pow_mul, h₀ ζ P h, h₁ ζ P h, ← pow_mul, ← pow_mul, Nat.mul_comm D₀ D₁]
  obtain ⟨a, b, ha, hb, hab⟩ := hpow I₀ I' I hmI₀ hmI
  obtain ⟨c, d, hc, hd, hcd⟩ := hpow J₀ J' J hmJ₀ hmJ
  have hn := hN yy.A I₀ I' a b hI₀ hI'.1 ha hb (htube I₀ I' hI₀ hI'.1 a b hab)
  refine (hiff ζ P hl hsnc).trans ((isDominatedAt_iff_of_normalizedBlowup_eq yy.A hn ζ).trans ?_)
  exact hS yy.A I' J₀ J' c d hI'.1 hJ₀ hJ'.1 hc hd (htube J₀ J' hJ₀ hJ'.1 c d hcd) ζ hl.1

theorem constOnDiscIffDominated_of_tiltBallIff (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hB : ConstOnBallIffDominated p Λ kb) (hSt : OneIdealIsStable p Λ kb)
    (hN : NormalizedBlowupUnitIdealEq p Λ) : ConstOnDiscIffDominated p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy
  have h1 := hB O Vp red t KV F eqv V Tv r₀ om hstd yy
  exact ⟨h1, isConstOnUnitBall_iff_isDominatedAt_oneIdeal_of_forall hstd yy (hSt O Vp red t KV F eqv V Tv r₀ om om hstd yy)
    (hN KV F eqv V Tv r₀ hstd.2.2.2.2.2.2.2.1) h1⟩

end TiltIdealCorrespondence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
