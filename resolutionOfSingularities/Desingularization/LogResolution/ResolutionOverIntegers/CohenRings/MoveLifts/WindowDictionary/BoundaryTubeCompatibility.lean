import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LiftsOfBoundaryTubePoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PullbackIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SncOfProductChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundations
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.ext {k K : Type u} [CommRing k] [Field K] [Algebra k K] {w w' : LocalSeminorm k K} (h1 : w.R = w'.R)
    (h2 : ∀ f, w.v f = w'.v f) : w = w' := by
  cases w
  cases w'
  simp only at h1 h2
  subst h1
  congr
  funext f
  exact h2 f

end BallRepresentatives

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.boundaryTube_compatible : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.LiftSeminormMemBoundaryTube.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I' hI ζ z τ wb h1 h2 h3 h4
  have hw : wb = ProductPullbackNormAndSncPrincipal.restrictSeminormPoint yy.ib ζ := by
    have ho := ProductPullbackNormAndSncPrincipal.liesOver_restrictPoint yy.ib h2 h3
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.ext (h4.1.trans ho.1.symm) (fun f => (h4.2 f).trans (ho.2 f).symm)
  subst hw
  obtain ⟨hζR, hζ1, -, -, -⟩ := h1
  obtain ⟨w, ⟨-, -, R'', ⟨hR''X, hR''z⟩, hc⟩, hzw⟩ := z.2
  have hwζ : w = ζ := LocalSeminormComparison.localSeminorm_eq_of_over hzw h2
  subst hwζ
  set g : yy.tiltData.Kb := ∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a with hg
  obtain ⟨-, -, -, -, -, hRb, -, -, -⟩ := TiltSeminormPointsCoverOfMoveRefinement.exists_productChart_boundaryIdeal_eq_span_monomial yy hζR
  obtain ⟨-, -, -, -, -, hRc, -, -, -⟩ := TiltSeminormPointsCoverOfMoveRefinement.exists_productChart_boundaryIdeal_eq_span_monomial yy hR''X
  refine ⟨hRb, ?_, R''.comap yy.ib, ⟨hRc, ?_⟩, ProductPullbackNormAndSncPrincipal.hasCenterOn_restrictSeminormPoint_comap yy.ib w hc⟩
  · show (1 : yy.tiltData.Kb) ∈ yy.tiltData.T.Fb.π (w.R.comap yy.ib)
    rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.pullback_self_eq (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.gradingProperties kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties kb) yy.tiltData.T.Fb.var yy.tiltData.T.Fb.idl hRb,
      yy.tiltData.clauses.2.2.2.2.2.2.2.1 _ hRb]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (TiltSeminormPointsCoverOfMoveRefinement.mem_span_monomial_of_mem_boundaryIdeal yy hζR 1 hζ1)
    rw [Subalgebra.smul_def, smul_eq_mul] at hr
    have hg0 : yy.ib g ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact zero_ne_one hr
    have hinv : g⁻¹ ∈ w.R.comap yy.ib := by
      show yy.ib g⁻¹ ∈ w.R
      rw [map_inv₀, ← (eq_inv_of_mul_eq_one_left hr)]
      exact r.2
    refine Submodule.mem_span_singleton.2 ⟨⟨g⁻¹, hinv⟩, ?_⟩
    rw [Subalgebra.smul_def]
    exact (inv_mul_cancel₀ (fun h => hg0 (by rw [h, map_zero])))
  · intro h1'
    apply hR''z
    rw [yy.tiltData.clauses.2.2.2.2.2.2.2.1 _ hRc] at h1'
    rw [TiltSeminormPointsCoverOfMoveRefinement.pullback_eq_span_monomial yy hR''X]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1'
    rw [Subalgebra.smul_def, smul_eq_mul] at hr
    refine Submodule.mem_span_singleton.2 ⟨⟨yy.ib r, r.2⟩, ?_⟩
    rw [Subalgebra.smul_def]
    show yy.ib r * yy.ib g = 1
    rw [← map_mul, show (r : yy.tiltData.Kb) * g = 1 from hr, map_one]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
