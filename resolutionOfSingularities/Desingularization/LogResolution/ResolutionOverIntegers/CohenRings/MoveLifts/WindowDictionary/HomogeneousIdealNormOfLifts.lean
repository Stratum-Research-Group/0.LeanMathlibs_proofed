import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LiftsOfBoundaryTubePoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SncOfProductChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.IdealOfLocalRootsOfMaxNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ValuationSubalgebraOfSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace BallRepresentatives

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.idealNorm_nonneg {kb : Type u} [Field kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (J : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K) (w : A.Point) :
    0 ≤ A.idealNorm J w :=
  Real.sSup_nonneg (by rintro t ⟨R, -, -, f, -, rfl⟩; exact w.nonneg f)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.boundaryTube_mono {k K : Type u} [CommRing k] [Field K] [Algebra k K] {jj : ℕ} (F : EquivariantBoundaryVariety k K jj) {O O' : PointSpace k K}
    (h : O ⊆ O') {w : LocalSeminorm k K} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O) : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O' := by
  obtain ⟨h1, h2, R, ⟨hR, hz⟩, hc⟩ := hw
  exact ⟨h1, h2, R, ⟨h hR, hz⟩, hc⟩

end BallRepresentatives

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.existsHomogeneousIdealNormEqPow_of_lifts (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.ChartNormPowEqSupGenerators.{u}) (hLi : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.ExistsLiftOfBoundaryTubePoint.{u}) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.LiftSeminormMemBoundaryTube.{u}) (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.HomogeneousComponentNormLe.{u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.ExistsHomogeneousIdealNormEqPow.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I' hI
  have hGl : ExistsIdealOfLocalRootsOfMaxNorm kb := existsIdealOfLocalRootsOfMaxNorm kb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.idealSheafProperties kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.integralClosureProperties kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativeCriterion kb)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties kb)
  have hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite p kb := (hstd.1).elim fun _ h => h.elim fun _ h => h.elim fun _ h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.isFrobeniusFinite_of_frobeniusLiftBase h
  have hInv : HomogeneousClosureOfNormBounds kb := homogeneousClosureOfNormBounds_of_valuativeCriterion kb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties kb)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.gradingProperties kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.idealSheafProperties kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.integralClosureProperties kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.integralClosureInvariant kb hF)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativeCriterion kb)
  have hLoc := hL p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy I' hI
  have hLift := hLi p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy I' hI
  have hTz := hT p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy I' hI
  let G : LocalSeminorm kb yy.tiltData.Kb → ℝ := fun w => sSup {t | ∃ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb),
    ζ ∈ yy.A.F.tube yy.A.space ∧ LiesOverSeminormPoint z.1 ζ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction yy.ib z.1 τ ∧ τ.LiesOver w ∧ t = yy.A.idealNorm I' ζ}
  have key : ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb),
      ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction yy.ib z.1 τ → τ.LiesOver wb → wb ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb yy.tiltData.T.Fb.X →
      G wb = yy.A.idealNorm I' ζ := by
    intro ζ z τ wb h1 h2 h3 h4 hwz
    obtain ⟨hwR, hw1, R, ⟨hRX, hRz⟩, hc⟩ := hwz
    obtain ⟨Ach, -, hRA, -, d, T, hd, -, -, hv⟩ := hLoc R hRX hRz
    have hwA : wb ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb (spec Ach) := ⟨hwR, hw1, R, ⟨hRA, hRz⟩, hc⟩
    have hset : {t | ∃ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb),
        ζ ∈ yy.A.F.tube yy.A.space ∧ LiesOverSeminormPoint z.1 ζ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction yy.ib z.1 τ ∧ τ.LiesOver wb ∧ t = yy.A.idealNorm I' ζ} =
        {yy.A.idealNorm I' ζ} := by
      ext t
      constructor
      · rintro ⟨ζ', z', τ', g1, g2, g3, g4, rfl⟩
        have e1 := hv ζ z τ wb h1 h2 h3 h4 hwA
        have e2 := hv ζ' z' τ' wb g1 g2 g3 g4 hwA
        exact (pow_left_inj₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.idealNorm_nonneg yy.A I' ζ') (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.idealNorm_nonneg yy.A I' ζ) hd.ne').1 (e2.trans e1.symm)
      · rintro rfl
        exact ⟨ζ, z, τ, h1, h2, h3, h4, rfl⟩
    show sSup _ = _
    rw [hset, csSup_singleton]
  have hO : IsOpenSubspace yy.tiltData.T.Fb.X yy.tiltData.T.Fb.X := ⟨subset_rfl, fun R hR => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties kb).pt yy.tiltData.T.Fb.var hR⟩
  have hpos : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb yy.tiltData.T.Fb.X, 0 < G w := by
    intro w hw
    obtain ⟨ζ, z, τ, h1, h2, h3, h4, h5⟩ := hLift w hw
    rw [key ζ z τ w h1 h2 h3 h4 hw]
    exact h5
  have hloc' : ∀ R ∈ yy.tiltData.T.Fb.X, (1 : yy.tiltData.Kb) ∉ pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π R →
      ∃ Ach, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ R ∈ spec Ach ∧ spec Ach ⊆ yy.tiltData.T.Fb.X ∧
        ∃ (d : ℕ) (T : Finset yy.tiltData.Kb), 0 < d ∧ (∀ f ∈ T, f ∈ Ach) ∧
          IsCosupportedIn (spec Ach) (fun R' => spanIn R' (T : Set yy.tiltData.Kb)) (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) ∧
          ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb (spec Ach), G w ^ d = ⨆ f ∈ T, w.v f := by
    intro R hR hz
    obtain ⟨Ach, hA, hRA, hAX, d, T, hd, hTA, hcos, hv⟩ := hLoc R hR hz
    refine ⟨Ach, hA, hRA, hAX, d, T, hd, hTA, hcos, fun w hw => ?_⟩
    have hw' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.boundaryTube_mono yy.tiltData.T.Fb hAX hw
    obtain ⟨ζ, z, τ, h1, h2, h3, h4, -⟩ := hLift w hw'
    rw [key ζ z τ w h1 h2 h3 h4 hw']
    exact hv ζ z τ w h1 h2 h3 h4 hw
  obtain ⟨d₀, J, hd₀, hJ, hJc, hJv⟩ := hGl yy.tiltData.Kb _ yy.tiltData.T.Fb yy.tiltData.T.Fb.X G hO hpos hloc'
  have hJv' : ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb),
      ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction yy.ib z.1 τ → τ.LiesOver wb →
      yy.A.idealNorm I' ζ ^ d₀ = idealNorm yy.tiltData.T.Fb.X J wb := by
    intro ζ z τ wb h1 h2 h3 h4
    have hwz := hTz ζ z τ wb h1 h2 h3 h4
    rw [← key ζ z τ wb h1 h2 h3 h4 hwz]
    exact hJv wb hwz
  have hIcl := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.integralClosureProperties kb
  refine ⟨integralClosureIdeal J, d₀, hd₀, hIcl.idl hJ, ?_, ?_, ?_⟩
  · exact hInv yy.tiltData.Kb _ yy.tiltData.T.Fb yy.tiltData.T.Fb.X J hO yy.tiltData.T.Fb.inv hJ hJc
      (hTor p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy I' hI J d₀ hd₀ hJ hJc hJv')
  · intro R hR f hf
    obtain ⟨hfR, n, hn⟩ := hJc R hR hf
    refine ⟨hfR, n, ?_⟩
    have hs := (hIcl.span (R := R) (I := J R))
    show f ^ n ∈ spanIn R (idealIntegralClosure R (J R))
    rw [hs.1]
    exact hs.2.2.1 hn
  · intro ζ z τ wb h1 h2 h3 h4
    have hwz := hTz ζ z τ wb h1 h2 h3 h4
    obtain ⟨-, -, R, ⟨hRX, -⟩, hc⟩ := hwz
    rw [hJv' ζ z τ wb h1 h2 h3 h4]
    exact ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties kb).norm_ops yy.tiltData.T.Fb.var hJ hJ ⟨R, hRX, hc⟩).2.2.2.1.symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
