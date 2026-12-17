import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallTransitivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.EvaluationAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.ChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialChartLift
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace BallSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.untiltNorm_lt_one_iff {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (z : WittVector p O) :
    untiltNorm Vp ξ z < 1 ↔ Vp.v (WittVector.constantCoeff z) < 1 := by
  have h1 : untiltNorm Vp ξ z ≤ 1 := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.1 z
  have h2 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials.untiltNorm_eq_one_iff (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ z
  have h3 : Vp.v (WittVector.constantCoeff z) ≤ 1 := Vp.le_one _
  have e : WittVector.constantCoeff z = z.coeff 0 := rfl
  rw [e] at h3 ⊢
  constructor
  · intro h; exact lt_of_le_of_ne h3 (fun h' => (ne_of_lt h) (h2.2 h'))
  · intro h; exact lt_of_le_of_ne h1 (fun h' => (ne_of_lt h) (h2.1 h'))

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_eq_untiltFieldNorm_eval (P : UntiltPoint Vp Λ K tb) {x : K} (h : x ∈ P.R) : P.seminorm x = untiltFieldNorm Vp P.ξ (P.η ⟨x, h⟩) :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter.seminorm_eq_untiltFieldNorm_eval P ⟨x, h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.isUnitIn_of_seminorm_ne_zero (Q : UntiltPoint Vp Λ K tb) {x : K} (h : x ∈ Q.R) (hv : Q.seminorm x ≠ 0) : IsUnitIn Q.R x := by
  by_contra hn
  have h0 := (Q.ker ⟨x, h⟩).2 hn
  obtain ⟨-, -, -, -, hN0, -, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp Q.ξ Q.dist
  apply hv
  rw [seminorm_eq_untiltFieldNorm_eval Q h, h0, (hN0 0).2 rfl]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_mul (P : UntiltPoint Vp Λ K tb) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x * y) = P.seminorm x * P.seminorm y := by
  rw [seminorm_eq_untiltFieldNorm_eval P hx, seminorm_eq_untiltFieldNorm_eval P hy, seminorm_eq_untiltFieldNorm_eval P (P.R.mul_mem hx hy)]
  have e : (⟨x * y, P.R.mul_mem hx hy⟩ : P.R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  obtain ⟨-, -, hmul, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  rw [e, map_mul, hmul]; push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_nonneg {x : K} (P : UntiltPoint Vp Λ K tb) : 0 ≤ P.seminorm x := by
  unfold UntiltPoint.seminorm; split_ifs <;> simp

variable {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K tb}
  {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_eq_one_of_isUnitIn {P : UntiltPoint Vp Λ K tb} {R : Subalgebra Λ K} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {s : K} (hs : IsUnitIn R s) : P.seminorm s = 1 :=
  le_antisymm (hc.2 s hs.1).1 (not_lt.1 fun h => (hc.2 s hs.1).2.1 h hs)

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.untiltFieldNorm_teichmuller (P : UntiltPoint Vp Λ K tb) (b : O) :
    untiltFieldNorm Vp P.ξ (algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p b))) = Vp.v b := by
  obtain ⟨hN1, -, -, -, -, hN6, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  rw [hN6, hN1, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp P.ξ P.dist).1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.isCloseToTeichmuller_mul (P : UntiltPoint Vp Λ K tb) {m m' : K} {b b' : O} (h : IsCloseToTeichmuller P m b) (h' : IsCloseToTeichmuller P m' b') :
    IsCloseToTeichmuller P (m * m') (b * b') := by
  obtain ⟨hm, hlt⟩ := h
  obtain ⟨hm', hlt'⟩ := h'
  obtain ⟨-, -, hmul, hadd, -, -, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  refine ⟨P.R.mul_mem hm hm', ?_⟩
  set z := P.η ⟨m, hm⟩
  set z' := P.η ⟨m', hm'⟩
  set T := algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p b))
  set T' := algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p b'))
  have hT : untiltFieldNorm Vp P.ξ T = Vp.v b := untiltFieldNorm_teichmuller P b
  have hT' : untiltFieldNorm Vp P.ξ T' = Vp.v b' := untiltFieldNorm_teichmuller P b'
  have lt1 : untiltFieldNorm Vp P.ξ (z - T) < Vp.v b := by exact_mod_cast hlt
  have lt2 : untiltFieldNorm Vp P.ξ (z' - T') < Vp.v b' := by exact_mod_cast hlt'
  have hb0 : 0 < Vp.v b := lt_of_le_of_lt zero_le lt1
  have hb0' : 0 < Vp.v b' := lt_of_le_of_lt zero_le lt2
  have hz : untiltFieldNorm Vp P.ξ z ≤ Vp.v b := by
    have := hadd (z - T) T
    rw [sub_add_cancel, hT] at this
    exact this.trans (max_le lt1.le le_rfl)
  have e1 : P.η ⟨m * m', P.R.mul_mem hm hm'⟩ = z * z' := by
    rw [show (⟨m * m', P.R.mul_mem hm hm'⟩ : P.R) = ⟨m, hm⟩ * ⟨m', hm'⟩ from rfl, map_mul]
  have e2 : algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p (b * b'))) = T * T' := by
    rw [map_mul, map_mul, map_mul]
  rw [e1, e2, Valuation.map_mul]
  have e3 : z * z' - T * T' = z * (z' - T') + T' * (z - T) := by ring
  rw [e3]
  have c1 : untiltFieldNorm Vp P.ξ (z * (z' - T')) < Vp.v b * Vp.v b' := by
    rw [hmul]
    calc untiltFieldNorm Vp P.ξ z * untiltFieldNorm Vp P.ξ (z' - T') ≤ Vp.v b * untiltFieldNorm Vp P.ξ (z' - T') := mul_le_mul_of_nonneg_right hz zero_le
      _ < Vp.v b * Vp.v b' := mul_lt_mul_of_pos_left lt2 hb0
  have c2 : untiltFieldNorm Vp P.ξ (T' * (z - T)) < Vp.v b * Vp.v b' := by
    rw [hmul, hT', mul_comm (Vp.v b)]; exact mul_lt_mul_of_pos_left lt1 hb0'
  exact_mod_cast lt_of_le_of_lt (hadd _ _) (max_lt c1 c2)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.HaveCommonNonzeroTilt (P Q : UntiltPoint Vp Λ K tb) (m : K) : Prop := ∃ b : O, b ≠ 0 ∧ IsCloseToTeichmuller P m b ∧ IsCloseToTeichmuller Q m b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.haveCommonNonzeroTilt_mul {P Q : UntiltPoint Vp Λ K tb} {m m' : K} (h : HaveCommonNonzeroTilt P Q m) (h' : HaveCommonNonzeroTilt P Q m') : HaveCommonNonzeroTilt P Q (m * m') := by
  obtain ⟨b, hb, h1, h2⟩ := h
  obtain ⟨b', hb', h1', h2'⟩ := h'
  refine ⟨b * b', fun h0 => ?_, isCloseToTeichmuller_mul P h1 h1', isCloseToTeichmuller_mul Q h2 h2'⟩
  have := congrArg Vp.v h0
  rw [Valuation.map_mul, Valuation.map_zero, mul_eq_zero] at this
  rcases this with h | h
  · exact hb (Vp.eq_zero _ h)
  · exact hb' (Vp.eq_zero _ h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.isCloseToTeichmuller_one (P : UntiltPoint Vp Λ K tb) : IsCloseToTeichmuller P 1 1 := by
  refine ⟨P.R.one_mem, ?_⟩
  have e : (⟨1, P.R.one_mem⟩ : P.R) = 1 := rfl
  rw [e, map_one, map_one, map_one, map_one, sub_self, Valuation.map_one]
  obtain ⟨-, -, -, -, hN0, -, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  rw [(hN0 0).2 rfl]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.haveCommonNonzeroTilt_one (P Q : UntiltPoint Vp Λ K tb) : HaveCommonNonzeroTilt P Q 1 :=
  ⟨1, fun h => by have := congrArg Vp.v h; simp at this, isCloseToTeichmuller_one P, isCloseToTeichmuller_one Q⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.haveCommonNonzeroTilt_pow {P Q : UntiltPoint Vp Λ K tb} {m : K} (h : HaveCommonNonzeroTilt P Q m) (n : ℕ) : HaveCommonNonzeroTilt P Q (m ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact haveCommonNonzeroTilt_one P Q
  | succ n ih => rw [pow_succ]; exact haveCommonNonzeroTilt_mul ih h

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ}
variable {π : IdealSheaf Λ K} {U : PointSpace Λ K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K tb}
  {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.isCloseToTeichmuller_of_isChartLift (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) P j τ) (a : c.A) (s : c.S)
    (hs : Ideal.Quotient.mk _ s = c.fch.ι a) (b : O)
    (h : untiltNorm Vp (j (c.C.definingEquation p)) (j s - WittVector.teichmuller p b) < Vp.v b) : IsCloseToTeichmuller P (a : K) b := by
  obtain ⟨h0, hη⟩ := hP.2.2 a s hs
  obtain ⟨hN1, -, -, -, -, hN6, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  refine ⟨h0, ?_⟩
  have e : P.η ⟨(a : K), h0⟩ = algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (j s)) := hη.symm
  rw [e, ← map_sub, ← map_sub, hN6, hN1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq Vp (EvaluationAtCenter.span_untiltGenerator_eq_span_definingEquation (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) hP)]
  exact_mod_cast h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.haveCommonNonzeroTilt_of_isUnitIn (hAC : MonicPolynomialsHaveRoots Vp) {R : Subalgebra Λ K} (hcP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) (hcQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R)
    (hres : ∀ f (hPf : f ∈ P.R) (hQf : f ∈ Q.R), f ∈ R → ∀ a : WittVector p O,
      algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ a) = P.η ⟨f, hPf⟩ →
      untiltFieldNorm Vp Q.ξ (Q.η ⟨f, hQf⟩ - algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ a)) < 1)
    {u : K} (hu : IsUnitIn R u) : HaveCommonNonzeroTilt P Q u := by
  have huP : u ∈ P.R := hcP.1 hu.1
  have huQ : u ∈ Q.R := hcQ.1 hu.1
  have hv : P.seminorm u = 1 := seminorm_eq_one_of_isUnitIn hcP hu
  rw [seminorm_eq_untiltFieldNorm_eval P huP] at hv
  have hv' : untiltFieldNorm Vp P.ξ (P.η ⟨u, huP⟩) = 1 := by exact_mod_cast hv
  obtain ⟨-, -, -, -, hN0, -, hN7⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  obtain ⟨x, hx⟩ := (hN7 _).1 hv'.le
  obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, hb⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed Vp hAC P.ξ P.dist a0
  have e : algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p b)) = P.η ⟨u, huP⟩ := by
    rw [← hx]; congr 1; exact (Ideal.Quotient.eq.2 hb).symm
  have hvb : Vp.v b = 1 := by rw [← untiltFieldNorm_teichmuller P b, e, hv']
  refine ⟨b, fun h0 => by rw [h0, Valuation.map_zero] at hvb; exact zero_ne_one hvb, ⟨huP, ?_⟩, ⟨huQ, ?_⟩⟩
  · rw [← e, sub_self, (hN0 0).2 rfl, hvb]; simp
  · have := hres u huP huQ hu.1 _ e
    rw [hvb]; exact_mod_cast this

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_one (P : UntiltPoint Vp Λ K tb) : P.seminorm 1 = 1 := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P).one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_zero (P : UntiltPoint Vp Λ K tb) : P.seminorm 0 = 0 := by
  obtain ⟨-, -, -, -, hN0, -, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  rw [seminorm_eq_untiltFieldNorm_eval P P.R.zero_mem]
  have e : (⟨0, P.R.zero_mem⟩ : P.R) = 0 := rfl
  rw [e, map_zero, (hN0 0).2 rfl]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_pow (P : UntiltPoint Vp Λ K tb) {x : K} (hx : x ∈ P.R) (n : ℕ) : P.seminorm (x ^ n) = P.seminorm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, seminorm_one]
  | succ n ih => rw [pow_succ, seminorm_mul P (P.R.pow_mem hx n) hx, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_add_le (P : UntiltPoint Vp Λ K tb) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) := by
  rw [seminorm_eq_untiltFieldNorm_eval P hx, seminorm_eq_untiltFieldNorm_eval P hy, seminorm_eq_untiltFieldNorm_eval P (P.R.add_mem hx hy)]
  have e : (⟨x + y, P.R.add_mem hx hy⟩ : P.R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  obtain ⟨-, -, -, hadd, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  rw [e, map_add]; exact_mod_cast hadd _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_le_of_mem_spanIn {R : Subalgebra Λ K} {P : UntiltPoint Vp Λ K tb} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {S : Set K} (hS : S ⊆ R) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ s ∈ S, P.seminorm s ≤ u) {x : K} (hx : x ∈ spanIn R S) : P.seminorm x ≤ u := by
  have key : x ∈ R ∧ P.seminorm x ≤ u := by
    unfold spanIn at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨hS hy, h y hy⟩
    | zero => exact ⟨R.zero_mem, by rw [seminorm_zero]; exact hu⟩
    | add y z _ _ hy hz =>
      exact ⟨R.add_mem hy.1 hz.1, (seminorm_add_le P (hc.1 hy.1) (hc.1 hz.1)).trans (max_le hy.2 hz.2)⟩
    | smul a y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨R.mul_mem a.2 hy.1, ?_⟩
      rw [seminorm_mul P (hc.1 a.2) (hc.1 hy.1)]
      calc P.seminorm a * P.seminorm y ≤ 1 * u := mul_le_mul (hc.2 a a.2).1 hy.2 (seminorm_nonneg P) zero_le_one
        _ = u := one_mul u
  exact key.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.isCenter_of_dominates {P : UntiltPoint Vp Λ K tb} {R R' : Subalgebra Λ K} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R') (hD : Dominates R' R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := by
  refine ⟨le_trans hD.1 hc.1, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := hc.2 f (hD.1 hf)
  refine ⟨h1, h2.trans ⟨fun hn hu => hn ⟨hD.1 hf, hu.2.1, hD.1 hu.2.2⟩, fun hn hu => ?_⟩⟩
  exact (hD.2 ⟨hf, hn⟩).2 hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.untiltIdealNorm_lt_one_of_mem_boundaryPoints [FaithfulSMul Λ K] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {eqv : PointSpace Λ K → Prop} {V : PointSpace Λ K} {T : IdealSheaf Λ K} {r₀ : ℕ}
    (hW : WindowHypotheses (p := p) F eqv V T r₀) {P : UntiltPoint Vp Λ K tb} (hP : P ∈ boundaryPoints (Vp := Vp) (t := tb) F V) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P < 1 := by
  set u := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P with hu_def
  have hu1 : u < 1 := hP.2
  have hu0 : 0 ≤ u := Real.sSup_nonneg (by rintro t ⟨R, -, -, f, -, rfl⟩; exact seminorm_nonneg P)
  have hr : 1 ≤ r₀ := by
    by_contra h0
    obtain rfl : r₀ = 0 := by omega
    obtain ⟨R, hR, hc⟩ := hP.1.2.2.1
    obtain ⟨m, -, hTm⟩ := hW.2.2.2.2.2.1.2.2 R hR
    have h1 : (1 : K) ∈ pullback F.X F.π R := by
      rw [hW.2.2.2.2.2.2.1 R hR m hTm, pow_zero]; exact Submodule.subset_span rfl
    have := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_lt_one_of_mem_pullback (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) F hc hP.2 1 h1).2
    rw [seminorm_one] at this; exact lt_irrefl _ this
  have hbdd : BddAbove {t | ∃ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ F.π R, t = P.seminorm f} :=
    ⟨1, by rintro t ⟨R, hR, hc, f, hf, rfl⟩; exact (hc.2 f (LiftedSeminorms.subset_of_isCoherentIdeal F.var F.idl hR hf)).1⟩
  have hB1 : u ^ ((r₀ : ℝ)⁻¹) < 1 := Real.rpow_lt_one hu0 hu1 (by positivity)
  have hB0 : 0 ≤ u ^ ((r₀ : ℝ)⁻¹) := Real.rpow_nonneg hu0 _
  refine lt_of_le_of_lt (Real.sSup_le ?_ hB0) hB1
  rintro t ⟨R, hR, hc, f, hf, rfl⟩
  obtain ⟨m, hmM, hTm⟩ := hW.2.2.2.2.2.1.2.2 R hR
  have hpi := hW.2.2.2.2.2.2.1 R hR m hTm
  have hmR : m ∈ R := hmM.1
  have hmpull : m ^ r₀ ∈ pullback F.X F.π R := by
    rw [hpi]; exact Submodule.subset_span rfl
  have hmv : P.seminorm m ^ r₀ ≤ u := by
    rw [← seminorm_pow P (hc.1 hmR)]
    refine seminorm_le_of_mem_spanIn hc ?_ hu0 ?_ hmpull
    · rintro g ⟨R'', hR'', hD, hg⟩; exact hD.1 (LiftedSeminorms.subset_of_isCoherentIdeal F.var F.idl hR'' hg)
    · rintro g ⟨R'', hR'', hD, hg⟩; exact le_csSup hbdd ⟨R'', hR'', isCenter_of_dominates hc hD, g, hg, rfl⟩
  have hfm : P.seminorm f ≤ P.seminorm m := by
    rw [hTm] at hf
    exact seminorm_le_of_mem_spanIn hc (by rintro g rfl; exact hmR) (seminorm_nonneg P) (by rintro g rfl; exact le_rfl) hf
  refine hfm.trans ?_
  have e := Real.pow_rpow_inv_natCast (seminorm_nonneg P (x := m)) (by omega : r₀ ≠ 0)
  rw [← e]
  exact Real.rpow_le_rpow (pow_nonneg (seminorm_nonneg P) _) hmv (by positivity)

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.untiltFieldNorm_one (P : UntiltPoint Vp Λ K tb) : untiltFieldNorm Vp P.ξ 1 = 1 := by
  have := seminorm_one P
  rw [seminorm_eq_untiltFieldNorm_eval P P.R.one_mem] at this
  have e : (⟨1, P.R.one_mem⟩ : P.R) = 1 := rfl
  rw [e, map_one] at this; exact_mod_cast this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.untiltFieldNorm_neg (P : UntiltPoint Vp Λ K tb) (z : UntiltField Vp P.ξ) : untiltFieldNorm Vp P.ξ (-z) = untiltFieldNorm Vp P.ξ z := by
  obtain ⟨-, -, hmul, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  have h1 : untiltFieldNorm Vp P.ξ (-1) * untiltFieldNorm Vp P.ξ (-1) = 1 := by
    rw [← hmul, neg_one_mul, neg_neg, untiltFieldNorm_one P]
  have h2 : untiltFieldNorm Vp P.ξ (-1) = 1 := by
    have h3 : ((untiltFieldNorm Vp P.ξ (-1) : ℝ)) * untiltFieldNorm Vp P.ξ (-1) = 1 := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ untiltFieldNorm Vp P.ξ (-1) := (untiltFieldNorm Vp P.ξ (-1)).2
    have : (untiltFieldNorm Vp P.ξ (-1) : ℝ) = 1 := le_antisymm (by nlinarith) (by nlinarith)
    exact_mod_cast this
  rw [neg_eq_neg_one_mul, hmul, h2, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_eq_of_isCloseToTeichmuller (P : UntiltPoint Vp Λ K tb) {m : K} {b : O} (h : IsCloseToTeichmuller P m b) : P.seminorm m = Vp.v b := by
  obtain ⟨hm, hlt⟩ := h
  rw [seminorm_eq_untiltFieldNorm_eval P hm]
  obtain ⟨-, -, -, hadd, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  set z := P.η ⟨m, hm⟩
  set T := algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p b))
  have hT : untiltFieldNorm Vp P.ξ T = Vp.v b := untiltFieldNorm_teichmuller P b
  have lt1 : untiltFieldNorm Vp P.ξ (z - T) < Vp.v b := by exact_mod_cast hlt
  have le1 : untiltFieldNorm Vp P.ξ z ≤ Vp.v b := by
    have := hadd (z - T) T
    rw [sub_add_cancel, hT] at this
    exact this.trans (max_le lt1.le le_rfl)
  have le2 : Vp.v b ≤ untiltFieldNorm Vp P.ξ z := by
    have := hadd z (-(z - T))
    have e : z + -(z - T) = T := by ring
    rw [e, hT, untiltFieldNorm_neg P] at this
    rcases le_max_iff.1 this with h | h
    · exact h
    · exact absurd h (not_le.2 lt1)
  exact_mod_cast le_antisymm le1 le2

end

end BallSeminorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
