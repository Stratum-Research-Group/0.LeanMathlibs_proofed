import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BallRepresentatives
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

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace BallRepresentatives

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ}
  {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.exists_mem_tube_liesOverSeminormPoint (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (z : TubeTiltPoint Vp yy.A) :
    ∃ ζ : yy.A.Point, ζ ∈ yy.A.F.tube yy.A.space ∧ LiesOverSeminormPoint z.1 ζ := by
  obtain ⟨w, hw, hzw⟩ := z.2
  obtain ⟨h1, h2, R, hR, hc⟩ := hw
  exact ⟨w, ⟨h1, h2, R, hR.1, hc⟩, hzw⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.idealNorm_eq_of_reflTransGen_moves (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (I' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K)
    (hc : ∀ (z z' : TubeTiltPoint Vp yy.A) (w w' : yy.A.Point), (yy.dict.omY z z' ∨ yy.dict.torY z z') →
      LiesOverSeminormPoint z.1 w → LiesOverSeminormPoint z'.1 w' → yy.A.idealNorm I' w' = yy.A.idealNorm I' w)
    {z z' : TubeTiltPoint Vp yy.A} (h : Relation.ReflTransGen (fun y y' => yy.dict.omY y y' ∨ yy.dict.torY y y') z z') :
    ∀ (w w' : yy.A.Point), LiesOverSeminormPoint z.1 w → LiesOverSeminormPoint z'.1 w' → yy.A.idealNorm I' w' = yy.A.idealNorm I' w := by
  induction h with
  | refl =>
    intro w w' hw hw'
    rw [LocalSeminormComparison.localSeminorm_eq_of_over hw hw']
  | tail hab hbc ih =>
    rename_i b c
    intro w w' hw hw'
    obtain ⟨u, -, hu⟩ := exists_mem_tube_liesOverSeminormPoint yy b
    rw [hc b c u w' hbc hu hw', ih w u hw hu]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.tiltIdealNorm_eq_of_reflTransGen_moves (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (I' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K)
    (hc : ∀ (z z' : TubeTiltPoint Vp yy.A) (w w' : yy.A.Point), (yy.dict.omY z z' ∨ yy.dict.torY z z') →
      LiesOverSeminormPoint z.1 w → LiesOverSeminormPoint z'.1 w' → yy.A.idealNorm I' w' = yy.A.idealNorm I' w)
    (Ib : IdealSheaf kb yy.tiltData.Kb) (e : ℕ)
    (hn : ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space →
        LiesOverSeminormPoint z.1 ζ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction yy.ib z.1 τ → τ.LiesOver wb → yy.A.idealNorm I' ζ ^ e = idealNorm yy.tiltData.T.Fb.X Ib wb)
    (hIb : IsCoherentIdeal yy.tiltData.T.Fb.X Ib)
    {z z' : TubeTiltPoint Vp yy.A} {τ τ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb} {w w' : LocalSeminorm kb yy.tiltData.Kb}
    (hz : Represents yy τ z) (hz' : Represents yy τ' z')
    (h : Relation.ReflTransGen (fun y y' => yy.dict.omY y y' ∨ yy.dict.torY y y') z z')
    (hw : τ.LiesOver w) (hw' : τ'.LiesOver w') : idealNorm yy.tiltData.T.Fb.X Ib w = idealNorm yy.tiltData.T.Fb.X Ib w' := by
  obtain ⟨ζ, hζ, hzζ⟩ := exists_mem_tube_liesOverSeminormPoint yy z
  obtain ⟨ζ', hζ', hzζ'⟩ := exists_mem_tube_liesOverSeminormPoint yy z'
  obtain ⟨τ₀, w₀, hr, ho, he⟩ := hz
  obtain ⟨τ₀', w₀', hr', ho', he'⟩ := hz'
  rw [he Ib hIb w hw, he' Ib hIb w' hw', ← hn ζ z τ₀ w₀ hζ hzζ hr ho, ← hn ζ' z' τ₀' w₀' hζ' hzζ' hr' ho',
    idealNorm_eq_of_reflTransGen_moves yy I' hc h ζ ζ' hzζ hzζ']

end

end BallRepresentatives

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.existsTiltContractionOfStableIdeal_of_homogeneous (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.ExistsHomogeneousIdealNormEqPow.{u}) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.BallRepsConnectedByMovesAndTorusUnits.{u}) (hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.ExistsLiftsSameReductionOfSameGeometricCenter.{u}) (hS : StableNormConstAlongMoves.{u}) :
    ExistsTiltContractionOfStableIdeal.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I' hI
  obtain ⟨Ib, e, he, h1, h2, h3, hn⟩ := hC p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy I' hI
  have hc := fun z z' w w' hm hw hw' => hS p O Vp Λ kb red t KV F eqv V Tv r₀ om om hstd yy I' hI z z' w w' hm hw hw'
  refine ⟨Ib, e, he, h1, h2, h3, hn, ?_, ?_⟩
  · intro P Q r τ τ' w w' hPi hBall hC1 hC2 hw hw'
    obtain ⟨z, z', hz, hz', hch⟩ := hB p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy P Q r τ τ' hPi hBall hC1 hC2
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.tiltIdealNorm_eq_of_reflTransGen_moves yy I' hc Ib e hn h1 hz hz' hch hw hw'
  · intro P P₁ P₂ R τ₁ τ₂ w₁ w₂ hP hr1 hr2 hR hG hc1 hc2 hw1 hw2
    obtain ⟨z₁, z₂, i, hz1, hz2, l1, l2, hred⟩ :=
      hF p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy P P₁ P₂ R τ₁ τ₂ hP hr1 hr2 hR hG hc1 hc2
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.tiltIdealNorm_eq_of_reflTransGen_moves yy I' hc Ib e hn h1 hz1 hz2 (yy.fibre z₁ z₂ ⟨P, hP⟩ i l1 l2 hred) hw1 hw2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
