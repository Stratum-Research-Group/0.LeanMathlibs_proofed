import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CommonApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.DefiningEquationSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltFieldNormEval
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal
universe u

namespace CommonApproximation
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm
section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂]
variable {mΛ : ℕ} {tΛ : Fin mΛ → Λ}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.exists_untiltMap_eq_eval_of_untiltRestrictsTo (ι : K →ₐ[Λ] K₂) {X' : UntiltPoint V Λ K₂ tΛ} {X : UntiltPoint V Λ K tΛ} (h : UntiltRestrictsTo ι X' X) {f : K} (hf : f ∈ X.R)
    (t : WittVector p O) (ht : untiltMap V X.ξ t = X.η ⟨f, hf⟩) :
    ∃ hf' : ι f ∈ X'.R, untiltMap V X'.ξ t = X'.η ⟨ι f, hf'⟩ := by
  obtain ⟨ξ, dist, R, η, ker⟩ := X
  simp only [UntiltRestrictsTo] at h
  obtain ⟨hξ, hR, hη⟩ := h
  subst hξ
  dsimp only at hf ht hR hη
  have hf' : ι f ∈ X'.R := by rw [hR] at hf; exact hf
  refine ⟨hf', ?_⟩
  have e := hη f hf hf'
  simp only [cast_eq] at e
  rw [ht]
  exact e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.seminorm_eq_untiltFieldNorm_eval (X : UntiltPoint V Λ K₂ tΛ) {f : K₂} (hf : f ∈ X.R) : X.seminorm f = (untiltFieldNorm V X.ξ (X.η ⟨f, hf⟩) : ℝ) := by
  unfold UntiltPoint.seminorm; rw [dif_pos hf]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.untiltFieldNorm_eval_le_one_of_seminorm_le_one {X : UntiltPoint V Λ K₂ tΛ} {f : K₂} (hf : f ∈ X.R) (h : X.seminorm f ≤ 1) :
    untiltFieldNorm V X.ξ (X.η ⟨f, hf⟩) ≤ 1 := by
  rw [seminorm_eq_untiltFieldNorm_eval X hf] at h; exact_mod_cast h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.isRelativelyClose_coord_and_untiltNorm_pos {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {Q : UntiltPoint V Λ K tΛ}
    {jP jQ : c.S →+* WittVector p O}
    {τP τQ : Fin c.n → O} (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c.C jP τP) (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) Q jQ τQ)
    (i : Fin c.n) (hi : i ∈ c.C.xs) :
    RelativeCloseness.IsRelativelyClose V Q.ξ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C jP jQ) (jP (c.C.coord i)) (jQ (c.C.coord i)) ∧ 0 < untiltNorm V Q.ξ (jP (c.C.coord i)) := by
  have hs1 : Ideal.span {jQ (c.C.definingEquation p)} = Ideal.span {Q.ξ} :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift.span_definingEquation_eq_span_untiltGenerator (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) hQ
  have cg1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_congr_of_span_eq V hs1
  have t := Finset.le_sup (f := fun i => untiltNorm V (jQ (c.C.definingEquation p)) (jQ (c.C.coord i) - jP (c.C.coord i)) /
      untiltNorm V (jQ (c.C.definingEquation p)) (jP (c.C.logFactor i))) (Finset.mem_univ i)
  rw [cg1, cg1] at t
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor at t; rw [if_pos hi] at t
  have hpos : 0 < untiltNorm V Q.ξ (jP (c.C.coord i)) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_lift_coord V hP Q.dist i hi]
    exact pos_iff_ne_zero.2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.v_ne_zero_of_isLift V hP i hi)
  refine ⟨?_, hpos⟩
  unfold RelativeCloseness.IsRelativelyClose
  exact (div_le_iff₀ hpos).1 t

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.valuation_eq_of_chartDistance_lt_one {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {Q : UntiltPoint V Λ K tΛ}
    {jP jQ : c.S →+* WittVector p O}
    {τP τQ : Fin c.n → O} (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c.C jP τP) (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) Q jQ τQ)
    (hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C jP jQ < 1) (i : Fin c.n) (hi : i ∈ c.C.xs) : V.v (τQ i) = V.v (τP i) := by
  have hcl := (isRelativelyClose_coord_and_untiltNorm_pos hP hQ i hi).1
  have e := RelativeCloseness.norm_eq_of_close Q.dist hd hcl
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_lift_coord V hQ.2.1 Q.dist i hi, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_lift_coord V hP Q.dist i hi] at e
  exact e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.exists_untiltMap_chartLift_eq_eval [Algebra K K₂] [IsScalarTower Λ K K₂] {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U}
    {X : UntiltPoint V Λ K tΛ} {X' : UntiltPoint V Λ K₂ tΛ} (h : UntiltRestrictsTo (IsScalarTower.toAlgHom Λ K K₂) X' X)
    {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) X j τ) (a : c.A) (s : c.S)
    (hs : Ideal.Quotient.mk _ s = c.fch.ι a) :
    ∃ h' : algebraMap K K₂ (a : K) ∈ X'.R, untiltMap V X'.ξ (j s) = X'.η ⟨_, h'⟩ := by
  obtain ⟨hs', e⟩ := hl.2.2 a s hs
  exact exists_untiltMap_eq_eval_of_untiltRestrictsTo _ h hs' (j s) e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.exists_untiltMap_prod_coord_pow_eq_eval [Algebra K K₂] [IsScalarTower Λ K K₂] {π : IdealSheaf Λ K} {U : PointSpace Λ K}
    {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {X : UntiltPoint V Λ K tΛ} {X' : UntiltPoint V Λ K₂ tΛ}
    (h : UntiltRestrictsTo (IsScalarTower.toAlgHom Λ K K₂) X' X) {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) X j τ) (k : Fin c.n → ℕ) :
    ∃ h' : algebraMap K K₂ ((∏ i, c.xA i ^ k i : c.A) : K) ∈ X'.R,
      untiltMap V X'.ξ (j (∏ i, c.C.coord i ^ k i)) = X'.η ⟨_, h'⟩ :=
  exists_untiltMap_chartLift_eq_eval h hl _ _ (by simp only [map_prod, map_pow, c.hx])
end
end CommonApproximation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
