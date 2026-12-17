import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.PointOverChartPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfChartPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace InjectiveEvaluation

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.InjectiveEvaluation.aeval_map_injective {k Kb K : Type*} [Field k] [Field Kb] [Field K] [Algebra k Kb] [Algebra k K]
    (ι : Kb →ₐ[k] K) {n : ℕ} (β : Fin n → K) (hind : AlgebraicIndependent ι.fieldRange β) :
    Function.Injective (fun Q : MvPolynomial (Fin n) Kb => MvPolynomial.aeval β (MvPolynomial.map ι.toRingHom Q)) := by
  let g : Kb →+* ι.fieldRange := ι.toRingHom.codRestrict ι.fieldRange (fun x => ⟨x, rfl⟩)
  have hg : (algebraMap ι.fieldRange K).comp g = ι.toRingHom := RingHom.ext fun _ => rfl
  have key : ∀ Q : MvPolynomial (Fin n) Kb, MvPolynomial.aeval β (MvPolynomial.map ι.toRingHom Q) =
      MvPolynomial.aeval β (MvPolynomial.map g Q) := by
    intro Q
    rw [← hg, ← MvPolynomial.map_map, MvPolynomial.aeval_map_algebraMap]
  intro Q₁ Q₂ h
  simp only [key] at h
  exact MvPolynomial.map_injective g g.injective (hind h)

end InjectiveEvaluation

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.constantCoeffValueEqOneOverChart (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : ConstantCoeffValueEqOneOverChart Vp Λ kb := by
  intro red mt t KV _ _ j FV TD ek CD K _ _ E τP hint hπ P Pc hPR hPh hPc
  obtain ⟨P₀, hP₀R, hP₀h, c₀, hc₀, hc₀eq⟩ := E.h_pol
  have hPEqPZero : P = P₀ := InjectiveEvaluation.aeval_map_injective E.ib E.β E.indep (hPh.trans hP₀h.symm)
  subst hPEqPZero
  obtain ⟨cπ, ⟨hπmem, hπη⟩, hcπ⟩ := hπ
  obtain ⟨c', hc'mem, hc'η⟩ := hint ⟨c₀, hc₀⟩
  obtain ⟨h0mem, h0η⟩ := hPc 0
  have hdom := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfChartPoint.isDomain Vp
  have hc0 : P.coeff 0 = 1 + (CD.D.πRb : TD.Kb) * c₀ := by
    rw [← MvPolynomial.constantCoeff_eq]; exact hc₀eq
  have hsub : (⟨P.coeff 0, h0mem⟩ : τP.R) = 1 + ⟨_, hπmem⟩ * ⟨c₀, hc'mem⟩ := Subtype.ext hc0
  rw [hsub, map_add, map_one, map_mul, hπη, hc'η, ← map_mul, ← map_one (algebraMap O (FractionRing O)),
    ← map_add] at h0η
  have hcoef : Pc.coeff 0 = 1 + cπ * c' := IsFractionRing.injective O (FractionRing O) h0η.symm
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, hcoef]
  refine Valuation.map_one_add_of_lt _ ?_
  rw [map_mul]
  calc Vp.v cπ * Vp.v c' ≤ Vp.v cπ * 1 := mul_le_mul_of_nonneg_left (Vp.le_one _) zero_le
    _ = Vp.v cπ := mul_one _
    _ < 1 := hcπ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
