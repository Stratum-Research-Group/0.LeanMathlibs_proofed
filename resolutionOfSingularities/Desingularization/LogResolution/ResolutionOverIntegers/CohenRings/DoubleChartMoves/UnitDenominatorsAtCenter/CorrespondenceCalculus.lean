import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.SectionLiftConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinates
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondenceCalculus

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem correspondenceCalculus (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : CorrespondenceCalculus.{u} Vp Λ kb := by
  intro red mt t KV _ _ j FV TD g g' hb hb' hg hg' hb0 hg0
  have hκX := TD.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x y xb yb ⟨m, a, b, hx, hxb, hab⟩ ⟨n, a', b', hy, hyb, hab'⟩
    refine ⟨m + n, a * a', b * b', ?_, ?_, ?_⟩
    · push_cast
      rw [← hx, ← hy]
      ring
    · push_cast
      rw [← hxb, ← hyb]
      ring
    · rw [map_mul, map_mul, map_mul, hab, hab']
  · rintro x xb ⟨m, a, b, hx, hxb, hab⟩
    refine ⟨m, a * g' ^ m, b * hb' ^ m, ?_, ?_, ?_⟩
    · push_cast
      rw [← hx]
      ring
    · push_cast
      rw [← hxb]
      ring
    · simp only [map_mul, map_pow, hab, hg']
  · intro x hx
    obtain ⟨n, hn⟩ := ChartCoordinates.exists_pow_mul_mem_of_mem_adjoinInverse g.2 hg0 hx
    obtain ⟨b, hb1⟩ := Ideal.Quotient.mk_surjective (TD.residueEquiv (Ideal.Quotient.mk _ ⟨_, hn⟩))
    refine ⟨(b : TD.Kb) * ((hb : TD.Kb)⁻¹) ^ n, ?_, n, ⟨_, hn⟩, b, ?_, ?_, hb1.symm⟩
    · exact mul_mem (ChartCoordinates.le_adjoinInverse _ _ b.2) (pow_mem (ChartCoordinates.inv_mem_adjoinInverse _ _) _)
    · exact mul_comm _ _
    · rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0, one_pow, mul_one]
  · rintro x xb xb' ⟨m, a, b, hx, hxb, hab⟩ ⟨m', a', b', hx', hxb', hab'⟩
    have hA : a * g ^ m' = a' * g ^ m := Subtype.ext (by push_cast; rw [← hx, ← hx']; ring)
    have hk : Ideal.Quotient.mk (Ideal.span {∏ i, TD.XbA i ^ TD.α i})
        (b * hb ^ m' - b' * hb ^ m) = 0 := by
      have : Ideal.Quotient.mk (Ideal.span {∏ i, TD.XbA i ^ TD.α i})
          (b * hb ^ m' - b' * hb ^ m) = TD.residueEquiv (Ideal.Quotient.mk _ (a * g ^ m' - a' * g ^ m)) := by
        rw [RingHom.map_sub, RingHom.map_sub, RingEquiv.map_sub]
        simp only [map_mul, map_pow, hab, hab', hg]
      rw [this, hA, sub_self, RingHom.map_zero, RingEquiv.map_zero]
    have hmem : b * hb ^ m' - b' * hb ^ m ∈ Ideal.span {∏ i, TD.XbA i ^ TD.α i} :=
      Ideal.Quotient.eq_zero_iff_mem.mp hk
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    refine ⟨m + m', c, ?_⟩
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    calc (xb - xb') * (hb : TD.Kb) ^ (m + m') = (xb * (hb : TD.Kb) ^ m) * (hb : TD.Kb) ^ m'
          - (xb' * (hb : TD.Kb) ^ m') * (hb : TD.Kb) ^ m := by ring
      _ = (b : TD.Kb) * (hb : TD.Kb) ^ m' - (b' : TD.Kb) * (hb : TD.Kb) ^ m := by rw [hxb, hxb']
      _ = (∏ i, TD.tiltCoord i ^ TD.α i) * (c : TD.Kb) := by rw [← hc']; ring
  · intro k
    exact ⟨0, TD.XA k, TD.XbA k, by simp, by simp, hκX k⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondenceCalculus
