import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveSup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.exists_eq_mul_valuation_eq_one_of_valuation_eq (V : PerfectCompleteValuation p O) {a b : O} (h : V.v a = V.v b) : ∃ u, b = a * u ∧ V.v u = 1 := by
  by_cases ha : a = 0
  · subst ha
    rw [map_zero] at h
    exact ⟨1, by rw [V.eq_zero b h.symm, zero_mul], map_one _⟩
  · obtain ⟨u, hu⟩ := V.dvd_of_le b a h.symm.le
    refine ⟨u, hu, ?_⟩
    have hva : V.v a ≠ 0 := fun h0 => ha (V.eq_zero a h0)
    have e : V.v b = V.v a * V.v u := by rw [hu, map_mul]
    rw [← h] at e
    exact mul_left_cancel₀ hva (e.symm.trans (mul_one _).symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.exists_mul_eq_one_of_valuation_eq_one (V : PerfectCompleteValuation p O) {c : O} (h : V.v c = 1) : ∃ w, c * w = 1 ∧ V.v w = 1 := by
  obtain ⟨w, hw⟩ := V.dvd_of_le 1 c (by rw [map_one, h])
  refine ⟨w, hw.symm, ?_⟩
  have := congrArg V.v hw
  rwa [map_one, map_mul, h, one_mul, eq_comm] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.valuation_eq_one_of_valuation_sub_one_lt_one (V : PerfectCompleteValuation p O) {c : O} (h : V.v (c - 1) < 1) : V.v c = 1 := by
  have e : c = 1 + (c - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact h), map_one]
end

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.valuationEqOfIsTiltAt : ValuationEqOfIsTiltAt k := by
  intro K' _ _ p _ O _ _ _ V _ _ hCy P x a b ⟨h, ha⟩ ⟨h', hb⟩
  obtain ⟨-, hdom, -⟩ := hCy P.ξ P.dist
  have e : algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p a)) =
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p b)) := by
    rw [← ha, ← hb]
  have e2 := IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ) e
  have hmem := Ideal.Quotient.eq.mp e2
  have hN := (ChartDistanceProperties.untiltNormIsValuation V) P.ξ P.dist
  rw [← hN.1 a, ← hN.1 b]
  exact hN.2.2.2.2.2.2.1 _ _ hmem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.untiltPoint_seminorm_nonneg {K' : Type u} [Field K'] [Algebra k K'] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k} (P : UntiltPoint V k K' t) (f : K') :
    0 ≤ P.seminorm f := by
  unfold UntiltPoint.seminorm; split_ifs <;> positivity

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.closedMoveIffOfOpenMove_of_boundaryIdealStable [IsLocalRing k] (hPi : GaussPoint.BoundaryIdealStable k) (hB : ClosedBallEqOfMemOpenBall k) (hT : ValuationEqOfIsTiltAt k) : ClosedMoveIffOfOpenMove k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N l X' hbase hbig P Q hPQ R
  have hp : F₀.p = p := F₀.pe
  have hr : untiltIdealNorm X'.F.X X'.F.π Q = untiltIdealNorm X'.F.X X'.F.π P :=
    (hPi K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N l X' hbase hbig).2.2.2 P hPQ.1 Q hPQ
  have BB := hB K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N l X' hbase hbig
  obtain ⟨hP, hQ, hball, htilt⟩ := hPQ
  have h0 : 0 ≤ untiltIdealNorm X'.F.X X'.F.π P :=
    Real.sSup_nonneg (fun t ht => by obtain ⟨_, _, _, f, _, rfl⟩ := ht; exact untiltPoint_seminorm_nonneg k P f)
  have hr1 : Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N) < 1 := by
    have h1 : untiltIdealNorm X'.F.X X'.F.π P ^ N < 1 := pow_lt_one₀ h0 hP.2.2.2 (by have := hbase.1; omega)
    have h2 : ((Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N) : NNReal) : ℝ) < 1 := by
      rw [Real.coe_toNNReal _ (pow_nonneg h0 _)]; exact h1
    exact_mod_cast h2
  constructor
  · rintro ⟨-, hR, hballQR, htQR⟩
    refine ⟨hP, hR, (BB P Q R _ hr1 hP hQ hR hball).1 (by rw [hr] at hballQR; exact hballQR), fun i => ?_⟩
    obtain ⟨vb1, c1, h1P, h1Q, hc1⟩ := htilt i
    obtain ⟨vb2, c2, h2Q, h2R, hc2⟩ := htQR i
    have hc1' : V.v (c1 - 1) < 1 := by simpa using hc1
    have hc2' : V.v c2 = 1 := by simpa using hc2
    obtain ⟨u, hu, hu1⟩ := exists_eq_mul_valuation_eq_one_of_valuation_eq V (hT K' p O V hCy Q _ _ _ h1Q h2Q)
    refine ⟨vb1, c1 * u * c2, h1P, ?_, ?_⟩
    · have e : vb1 * (c1 * u * c2) = vb2 * c2 := by rw [hu]; ring
      rw [e]; exact h2R
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [map_mul, map_mul, valuation_eq_one_of_valuation_sub_one_lt_one V hc1', hu1, hc2', one_mul, one_mul]
  · rintro ⟨-, hR, hballPR, htPR⟩
    refine ⟨hQ, hR, by rw [hr]; exact (BB P Q R _ hr1 hP hQ hR hball).2 hballPR, fun i => ?_⟩
    obtain ⟨vb1, c1, h1P, h1Q, hc1⟩ := htilt i
    obtain ⟨vb3, c3, h3P, h3R, hc3⟩ := htPR i
    have hc1' : V.v (c1 - 1) < 1 := by simpa using hc1
    have hc3' : V.v c3 = 1 := by simpa using hc3
    obtain ⟨u, hu, hu1⟩ := exists_eq_mul_valuation_eq_one_of_valuation_eq V (hT K' p O V hCy P _ _ _ h1P h3P)
    obtain ⟨w, hw, hw1⟩ := exists_mul_eq_one_of_valuation_eq_one V (valuation_eq_one_of_valuation_sub_one_lt_one V hc1')
    refine ⟨vb1 * c1, w * u * c3, h1Q, ?_, ?_⟩
    · have e : vb1 * c1 * (w * u * c3) = vb3 * c3 := by rw [hu]; linear_combination (vb1 * u * c3) * hw
      rw [e]; exact h3R
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [map_mul, map_mul, hw1, hu1, hc3', one_mul, one_mul]
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves
