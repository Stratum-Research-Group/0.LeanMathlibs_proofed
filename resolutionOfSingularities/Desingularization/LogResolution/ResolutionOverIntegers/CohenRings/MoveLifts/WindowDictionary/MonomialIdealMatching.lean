import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RefinedTiltPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.MonomialLiftOfInvertibleIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

def ExistsMonomialIdealMatching : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy2 : TiltFrameWithMonomialPullback Vp Λ kb red F V Tv r₀ om,
  ∀ aa, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F V aa → ∃ aa' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy2.A.K, yy2.A.F.IsAdmissibleIdeal yy2.A.space aa' ∧
    (∀ R ∈ yy2.A.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsMonomialIdeal yy2.A.boundaryIdeal aa' R ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy2.A.space aa') R) ∧
    ∀ ζ P, SeminormPointLiesOver yy2.toTiltFrame ζ P → yy2.A.idealNorm aa' ζ = untiltIdealNorm V aa P

theorem tiltMonomialIdealLiftsPrincipal_of_existsMatching (hM : ExistsMonomialIdealMatching.{u}) : TiltMonomialIdealLiftsPrincipalOfRefinedTilt.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy2 yy aa haa
  subst yy
  have hP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RelativeResolutionHypotheses.stableIdealAndLocalization kb
  obtain ⟨aa', hQ, hR, hv⟩ := hM p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy2 aa haa
  have hstr := hP.2.1 yy2.A.K yy2.A.j yy2.A.F yy2.A.space yy2.A.c yy2.A.space aa' yy2.A.pp
    (hP.2.2.2.2.2.2.2.2.sm _ _ _) (IdealNormMonotonicity.isOpenIn_self_of_isNormalSeparatedVariety yy2.A.F.var) (fun R hRX => (hR R hRX).1)
  refine ⟨aa', ⟨hQ, fun m hm R hRX q hq f hf d => IntegralClosureIdeal.mem_integralClosureIdeal_of_mem (hstr m hm R hRX q hq f hf d)⟩,
    ⟨le_rfl, fun ζ P hl => by rw [hv ζ P hl, pow_one]⟩, fun R hRX => (hR R hRX).2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
