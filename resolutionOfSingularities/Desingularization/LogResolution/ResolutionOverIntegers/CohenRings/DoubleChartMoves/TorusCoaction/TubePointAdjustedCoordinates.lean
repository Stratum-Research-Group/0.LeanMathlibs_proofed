import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.OpenMoveTubePredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace TorusWeightCharacter

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusWeightCharacter.torusWeightComponentIsKronecker : TorusWeightComponentIsKronecker := by
  intro l r k k'
  unfold torusWeight
  simp only [Fin.val_natAdd]
  by_cases h : k = k'
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro e
    exact h (Fin.ext (by omega))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusWeightCharacter.torusCharacter_torusWeight {l r : ℕ} (uu : Fin r → Oˣ) (k : Fin r) : torusCharacter uu (torusWeight l r k) = (uu k : O) := by
  unfold torusCharacter
  rw [Finset.prod_eq_single k]
  · rw [torusWeightComponentIsKronecker l r k k, if_pos rfl, zpow_one]
  · intro b _ hb
    rw [torusWeightComponentIsKronecker l r k b, if_neg (Ne.symm hb), zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusWeightCharacter.exists_unit_mul_eq_of_v_eq (Vp : PerfectCompleteValuation p O) {x y : O} (h : Vp.v x = Vp.v y) : ∃ u : Oˣ, x = y * u := by
  by_cases hy : y = 0
  · refine ⟨1, ?_⟩
    have h0 : Vp.v x = 0 := by rw [h, hy, map_zero]
    rw [Vp.eq_zero x h0, hy, zero_mul]
  · obtain ⟨a, ha⟩ := Vp.dvd_of_le x y h.le
    obtain ⟨b, hb⟩ := Vp.dvd_of_le y x h.ge
    have e : y * (a * b - 1) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← ha, ← hb, sub_self]
    have h0 : Vp.v y * Vp.v (a * b - 1) = 0 := by rw [← map_mul, e, map_zero]
    have hvy : Vp.v y ≠ 0 := fun h' => hy (Vp.eq_zero y h')
    have h1 : Vp.v (a * b - 1) = 0 := (mul_eq_zero.1 h0).resolve_left hvy
    have hab : a * b = 1 := sub_eq_zero.1 (Vp.eq_zero _ h1)
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusWeightCharacter.v_eq_of_isChartLift {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {V : PerfectCompleteValuation p O} {nt : ℕ} {t : Fin nt → Λ} {π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K} {U : PointSpace Λ K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {Q : UntiltPoint V Λ K t}
    {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) Q j τ)
    (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) Q j' τ') (i : Fin c.n) (hi : i ∈ c.C.xs) : V.v (τ i) = V.v (τ' i) := by
  obtain ⟨h1, e1⟩ := h.2.2 (c.xA i) (c.C.coord i) (c.hx i).symm
  obtain ⟨h2, e2⟩ := h'.2.2 (c.xA i) (c.C.coord i) (c.hx i).symm
  have hinj : Function.Injective (algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ)) := IsFractionRing.injective _ _
  have e : (Ideal.Quotient.mk (Ideal.span {Q.ξ}) (j (c.C.coord i))) = Ideal.Quotient.mk _ (j' (c.C.coord i)) :=
    hinj (e1.trans e2.symm)
  have hm : j (c.C.coord i) - j' (c.C.coord i) ∈ Ideal.span {Q.ξ} := Ideal.Quotient.eq.1 e
  obtain ⟨-, -, -, -, -, -, hcong, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V Q.ξ Q.dist
  rw [← UntiltChartLift.untiltNorm_lift_coord V h.2.1 Q.dist i hi, ← UntiltChartLift.untiltNorm_lift_coord V h'.2.1 Q.dist i hi]
  exact hcong _ _ hm

end TorusWeightCharacter

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusWeightCharacter in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsTubePointWithAdjustedCoordinates_of_torusTranslate {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hTC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsTorusTranslateOfTiltPoint Vp Λ kb) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.OpenMoves.ExistsTubePointWithAdjustedCoordinates Vp Λ kb := by
  intro red nt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V Tv r₀ KY _ _ Y hp hSup _ _ _ _ _ _ _ a Q jQ jQ' τQ τQ' ξ ξ'
    ξe ξe' ζ₀ hlQ hadm _ hξe hlQ' hadm' _ hξe' hint hval hlies
  classical
  have hv : ∀ s : ↥(Y.L a).doubleChart.P.J ⊕ Fin (Y.L a).doubleChart.P.numUnmatched,
      Vp.v (Sum.elim (fun i => ξ i.1) ξe s) = Vp.v (Sum.elim (fun i => ξ' i.1) ξe' s) := by
    intro s
    rcases s with ⟨i, hi⟩ | e
    · simp only [Sum.elim_inl]
      have hx := (Y.L a).doubleChart.P.hJ hi
      rw [hadm i hx, hadm' i hx]
      exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusWeightCharacter.v_eq_of_isChartLift hlQ hlQ' i hx
    · simp only [Sum.elim_inr]
      rw [hξe e, hξe' e]
  have hu : ∀ k, ∃ u : Oˣ, Sum.elim (fun i => ξ i.1) ξe ((Y.L a).doubleChart.P.componentLabel k) =
      Sum.elim (fun i => ξ' i.1) ξe' ((Y.L a).doubleChart.P.componentLabel k) * u := fun k => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusWeightCharacter.exists_unit_mul_eq_of_v_eq Vp (hv _)
  choose uu huu using hu
  obtain ⟨ζ', hint', hmove, hover⟩ := hTC red t FV TD ek F₀ N X' V r₀ KY Y hSup a ζ₀ uu hint
  refine ⟨ζ', hint', ?_, hover _ hlies⟩
  intro k
  have hX : ((Y.XA a k : Y.A a) : KY) ∈ Y.FY.G.pc (torusWeight l TD.r k) := by
    rw [Y.hXA a k]
    exact Y.FY_G _ _ (TD.clauses.2.2.2.2.2.2.2.2.2.2.1 k).2
  have hv0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ₀.1 ((Y.XA a k : Y.A a) : KY)
      (Sum.elim (fun i => ξ' i.1) ξe' ((Y.L a).doubleChart.P.componentLabel k)) := by
    rw [Y.hXA a k]
    exact hval k
  have h1 := hmove _ (Y.XA a k) _ hX hv0
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TorusWeightCharacter.torusCharacter_torusWeight, ← huu k, Y.hXA a k] at h1
  exact h1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
