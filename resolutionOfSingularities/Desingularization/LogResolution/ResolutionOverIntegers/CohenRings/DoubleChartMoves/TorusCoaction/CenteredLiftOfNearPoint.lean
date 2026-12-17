import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.OpenMoveTubePredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.CenterBoundaryPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.ZariskiChartSpecOfDominated
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltExtensionOverFreeVariables
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UnitValueOfUnitCoeff
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TeichmullerValues
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.CenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.ExtensionCenteredInChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.ExtensionUniformNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.LocalizingPolyPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartLiftTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CommonNonzeroTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace LiftSeminorm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.LiftSeminorm.untiltFieldNorm_cast (V : PerfectCompleteValuation p O) {ξ₁ ξ₂ : WittVector p O} (h : ξ₁ = ξ₂) (z : UntiltField V ξ₂) :
    untiltFieldNorm V ξ₁ (cast (congrArg (UntiltField V) h.symm) z) = untiltFieldNorm V ξ₂ z := by
  subst h
  rfl

section
variable {Vp : PerfectCompleteValuation p O} {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
  {nt : ℕ} {t : Fin nt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.LiftSeminorm.seminorm_eq_of_isRestriction {ι : K →ₐ[Λ] K'} {P' : UntiltPoint Vp Λ K' t} {P : UntiltPoint Vp Λ K t} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P) {x : K} (hx : x ∈ P.R) :
    P.seminorm x = P'.seminorm (ι x) := by
  obtain ⟨hξ, hR, hη⟩ := h
  have hx' : ι x ∈ P'.R := by
    rw [hR] at hx
    exact hx
  unfold UntiltPoint.seminorm
  rw [dif_pos hx, dif_pos hx', hη x hx hx', untiltFieldNorm_cast Vp hξ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.LiftSeminorm.seminorm_eq_one_of_isUnitIn {P : UntiltPoint Vp Λ K t} {z : Subalgebra Λ K} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P z) {b : K} (hb : b ∈ z) (hu : IsUnitIn z b) :
    P.seminorm b = 1 :=
  le_antisymm (hc.2 b hb).1 (not_lt.1 fun h => ((hc.2 b hb).2.mp h) hu)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.LiftSeminorm.seminorm_lt_one_iff_constantCoeff {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P : UntiltPoint Vp Λ K t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) P j τ) (a : c.A) (s : c.S)
    (hs : Ideal.Quotient.mk _ s = c.fch.ι a) : P.seminorm (a : K) < 1 ↔ Vp.v (WittVector.constantCoeff (j s)) < 1 := by
  obtain ⟨h, e⟩ := hP.2.2 a s hs
  obtain ⟨n1, -, -, -, -, n6, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp P.ξ P.dist
  rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.untiltNorm_lt_one_iff P.dist, ← n1, ← n6, e]
  exact (congrArg (· < 1) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_eq_untiltFieldNorm_eval P h)).to_iff.trans (by exact_mod_cast Iff.rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.LiftSeminorm.isCenter_of_isNear {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P Q : UntiltPoint Vp Λ K t}
    {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O} (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) P j τ)
    (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) Q j' τ') (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c.C j j') {R : Subalgebra Λ K}
    (hR : R ∈ spec c.A) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R := by
  obtain ⟨q, hq, rfl⟩ := hR
  obtain ⟨ϖ, hϖ, hn⟩ := hsc
  have hF : Vp.v (WittVector.constantCoeff (j' (c.C.definingEquation p))) < 1 := by
    obtain ⟨a, w, ha, -, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ c.C j' τ' hQ.2.1
    rw [e, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]
    simpa [WittVector.constantCoeff_apply] using ha
  have hd : ∀ s, Vp.v (WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s)) < 1 := fun s => by
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 (hn s)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.comp_apply, ← map_sub, ← map_mul] at hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hx)
    rw [← map_sub, show j' s - j s = x * WittVector.teichmuller p ϖ - y * j' (c.C.definingEquation p) by rw [hy]; ring, map_sub]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [map_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (Vp.le_one _)) (by simpa [WittVector.constantCoeff_apply] using hϖ)
    · rw [map_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (Vp.le_one _)) hF
  have hlt : ∀ a : c.A, P.seminorm (a : K) < 1 ↔ Q.seminorm (a : K) < 1 := fun a => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c.fch.ι a)
    rw [seminorm_lt_one_iff_constantCoeff hP a s hs, seminorm_lt_one_iff_constantCoeff hQ a s hs]
    constructor
    · intro h
      simpa using Valuation.map_add_lt Vp.v (hd s) h
    · intro h
      simpa using Valuation.map_sub_lt Vp.v h (hd s)
  have hQA : ∀ a : c.A, (a : K) ∈ Q.R ∧ Q.seminorm (a : K) ≤ 1 := fun a => hQ.1 a a.2
  have hPA : ∀ a : c.A, (a : K) ∈ P.R ∧ P.seminorm (a : K) ≤ 1 := fun a => hP.1 a a.2
  have hn0 : ∀ s : c.A, s ∉ q → (s : K) ≠ 0 := fun s hs h =>
    hs (by rw [show s = 0 from Subtype.ext h]; exact q.zero_mem)
  have h1 : ∀ s : c.A, s ∉ q → ¬ P.seminorm (s : K) < 1 := fun s hs h =>
    (hc.2 _ (Algebra.subset_adjoin (Or.inl s.2))).2.1 h
      ⟨Algebra.subset_adjoin (Or.inl s.2), hn0 s hs, Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)⟩
  have hu : ∀ s : c.A, s ∉ q → Q.seminorm (s : K) = 1 ∧ IsUnitIn Q.R (s : K) := fun s hs => by
    have h2 : Q.seminorm (s : K) = 1 := le_antisymm (hQA s).2 (not_lt.1 fun h => h1 s hs ((hlt s).2 h))
    exact ⟨h2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.isUnitIn_of_seminorm_ne_zero Q (hQA s).1 (by rw [h2]; exact one_ne_zero)⟩
  have hle : localizationAt c.A q ≤ Q.R := by
    unfold localizationAt
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact (hQA ⟨x, hx⟩).1
    · exact (hu b hb).2.2.2
  refine ⟨hle, fun f hf => ?_⟩
  obtain ⟨a, s, hs, e0⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hq).1 hf
  have hfs : f * s = a := by rw [e0, div_mul_cancel₀ _ (hn0 s hs)]
  have hfQ : Q.seminorm f = Q.seminorm (a : K) := by
    rw [← hfs, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_mul Q (hle hf) (hQA s).1, (hu s hs).1, mul_one]
  have hfP : P.seminorm f = P.seminorm (a : K) := by
    rw [← hfs, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_mul P (hc.1 hf) (hPA s).1,
      le_antisymm (hPA s).2 (not_lt.1 (h1 s hs)), mul_one]
  refine ⟨hfQ ▸ (hQA a).2, ?_⟩
  rw [hfQ, ← hlt a, ← hfP]
  exact (hc.2 f hf).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.LiftSeminorm.map_mem_and_map_nonUnitsIn_of_isCenter {ι : K →ₐ[Λ] K'} {P' : UntiltPoint Vp Λ K' t} {P : UntiltPoint Vp Λ K t} (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P) {A z : Subalgebra Λ K}
    {R : Subalgebra Λ K'} (hz : z ∈ spec A) (hcP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P z) (hcR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R) (hA : ∀ a ∈ A, ι a ∈ R) :
    (∀ x ∈ z, ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn z, ι x ∈ nonUnitsIn R := by
  have hsub : ∀ x ∈ z, ι x ∈ R := by
    obtain ⟨q, hq, rfl⟩ := hz
    have hle : localizationAt A q ≤ R.comap ι := by
      unfold localizationAt
      refine Algebra.adjoin_le ?_
      rintro y (hy | ⟨b, hbq, rfl⟩)
      · exact hA y hy
      · have hbz : (b : K) ∈ localizationAt A q := Algebra.subset_adjoin (Or.inl b.2)
        have hbi : (b : K)⁻¹ ∈ localizationAt A q := Algebra.subset_adjoin (Or.inr ⟨b, hbq, rfl⟩)
        have hb0 : (b : K) ≠ 0 := fun h => hbq (by
          have : b = 0 := Subtype.ext h
          rw [this]
          exact q.zero_mem)
        have hu : IsUnitIn (localizationAt A q) (b : K) := ⟨hbz, hb0, hbi⟩
        have h1 : P.seminorm b = 1 := seminorm_eq_one_of_isUnitIn hcP hbz hu
        have h2 : P'.seminorm (ι b) = 1 := by rw [← seminorm_eq_of_isRestriction hr (hcP.1 hbz), h1]
        have hbR : ι b ∈ R := hA _ b.2
        have hU : IsUnitIn R (ι b) := by
          by_contra hn
          have := (hcR.2 _ hbR).2.mpr hn
          rw [h2] at this
          exact lt_irrefl _ this
        show ι ((b : K)⁻¹) ∈ R
        rw [map_inv₀]
        exact hU.2.2
    intro x hx
    exact hle hx
  refine ⟨hsub, fun x hx => ⟨hsub x hx.1, fun hU => ?_⟩⟩
  have h1 : P.seminorm x < 1 := (hcP.2 x hx.1).2.mpr hx.2
  have h2 : P'.seminorm (ι x) < 1 := by
    rw [← seminorm_eq_of_isRestriction hr (hcP.1 hx.1)]
    exact h1
  exact ((hcR.2 _ (hsub x hx.1)).2.mp h2) hU
end

end LiftSeminorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsCentredLiftOfNearPoint_of_localizingPoly (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] (h8 : UntiltPointCenter.ExistsLocalizingPolyPresentation Vp Λ kb) (hExtCentredInChart : UntiltPointCenter.ExtensionIsCentredInChart Vp Λ kb) (hExtUniformNormLtOne : UntiltPointCenter.ExtensionUniformNormLtOne Vp Λ kb) :
    OpenMoves.ExistsCentredLiftOfNearPoint Vp Λ kb := by
  intro red nt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V Tv r₀ KY _ _ Y hp hstd _ _ _ hCy _ _ _ a P Q P' j' jQ τ₀ τQ
    hr hP' hChartLiftP hLQ hsc
  obtain ⟨z, hz, hcP⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift.exists_mem_spec_isCenter_of_isChartLift hCy _ hChartLiftP
  have hcQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q.1 z := LiftSeminorm.isCenter_of_isNear hChartLiftP hLQ hsc hz hcP
  obtain ⟨⟨-, -, ⟨R, hR, hcR⟩, -⟩, -⟩ := hP'
  have hA : ∀ x ∈ (Y.L a).doubleChart.zc.A, TD.ι x ∈ R := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := hR
    have h1 : TD.ι x ∈ (Y.L a).doubleChart.P.B₀ := by
      rw [(Y.L a).doubleChart.P.hB₀]
      exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩)))
    have h2 : TD.ι x ∈ (Y.L a).doubleChart.D.R := by
      rw [(Y.L a).doubleChart.P.hR]
      exact Algebra.subset_adjoin (Or.inl h1)
    exact Algebra.subset_adjoin (Or.inl h2)
  obtain ⟨hd1, hd2⟩ := LiftSeminorm.map_mem_and_map_nonUnitsIn_of_isCenter hr hz hcP hcR hA
  have hXV : FV.X = V := hstd.2.2.2.1
  have hzV : z ∈ V := hXV ▸ (Y.L a).doubleChart.zc.sub hz
  obtain ⟨-, -, -, -, hQV⟩ := UntiltPointCenter.centerIsBoundaryPoint Vp Λ kb red t X'.F FV V ek hstd Q.1 Q.2
  obtain ⟨hzA, hS⟩ := UntiltPointCenter.memZariskiChartSpecOfDominated Vp Λ kb red t X'.F FV V TD ek (Y.L a).doubleChart hstd z hzV R hR hd1 hd2
  have hQA := hS Q.1.R hQV hcQ.1
  obtain ⟨H, d₀, hHA, hHu, hd₀U, hHe⟩ := h8 red t X'.F FV V TD ek (Y.L a).doubleChart hstd z hzA R hR hd1 hd2
  have hle : ∀ x ∈ (Y.L a).doubleChart.zc.A, x ∈ z := by
    obtain ⟨q, -, rfl⟩ := hzA
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨c, hcU, hcv⟩ := UntiltPointCenter.existsTeichmullerValues_of_existsUnitValueOfUnitCoeff (UntiltPointCenter.existsUnitValueOfUnitCoeff Vp) Λ KV t Q.1 z (UntiltPointCenter.FreeFiberCoordIndex (Y.L a).doubleChart) H (UntiltPointCenter.unitCoords (Y.L a).doubleChart) hcQ
    (fun d => hle _ (hHA d)) hHu
  obtain ⟨Q', hrQ, ht, hsupp⟩ := UntiltPointCenter.existsUntiltExtensionOverFreeVariables Vp Λ KV TD.Kh t TD.ι (UntiltPointCenter.FreeFiberCoordIndex (Y.L a).doubleChart) (UntiltPointCenter.freeFiberCoordValue (Y.L a).doubleChart) Q.1 c
    (fun Pp h => (Y.L a).doubleChart.P.indep Pp h)
  have hv := hcv TD.Kh TD.ι (UntiltPointCenter.freeFiberCoordValue (Y.L a).doubleChart) Q' hrQ ht
  obtain ⟨hQR, hh0⟩ := UntiltPointCenter.extensionSupportMemChartSpec Vp Λ kb red t X'.F FV V TD ek (Y.L a).doubleChart hstd Q.1 z hzA hcQ hQA H d₀ hHA hd₀U hHe c
    hcU Q' hrQ ht hsupp hv
  obtain ⟨R', hR', hcen⟩ := hExtCentredInChart red t X'.F FV V TD ek (Y.L a).doubleChart hstd Q.1 z hzA hcQ c hcU Q' hrQ ht hQR hh0
  have hQX : Q'.R ∈ TD.T.F.X := (TD.T.chR _ (Y.L a).doubleChart.mem).2.1 hQR
  obtain ⟨h1', hn⟩ := hExtUniformNormLtOne red t X'.F FV V TD ek hstd Q.1 Q.2 hQV Q' hrQ hQX
  exact ⟨Q', hrQ, ⟨hQX, h1', ⟨R', hR', hcen⟩, hn⟩, hn⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsCentredLiftOfNearPoint (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : OpenMoves.ExistsCentredLiftOfNearPoint Vp Λ kb :=
  existsCentredLiftOfNearPoint_of_localizingPoly Vp Λ kb (UntiltPointCenter.existsLocalizingPolyPresentation Vp Λ kb) (UntiltPointCenter.extensionIsCentredInChart Vp Λ kb) (UntiltPointCenter.extensionUniformNormLtOne Vp Λ kb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
