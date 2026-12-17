import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.BallSupNormHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialLocalizationAtPrime
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations end Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialIdealNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialIdealNorm.exists_mul_mem_span_of_mem_span_localizationAt {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) (G : Set A) {z : K}
    (hz : z ∈ Submodule.span (localizationAt A q) (Subtype.val '' G)) :
    ∃ b : A, b ∉ q ∧ ∃ c ∈ Ideal.span G, (c : K) = z * b := by
  have h1 : (1 : A) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h)
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact ⟨1, h1, g, Ideal.subset_span hg, by simp⟩
  | zero => exact ⟨1, h1, 0, Ideal.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, c, hc, hce⟩ := hx
    obtain ⟨b', hb', c', hc', hce'⟩ := hy
    refine ⟨b * b', fun h => (hq.mem_or_mem h).elim hb hb', c * b' + c' * b,
      Ideal.add_mem _ (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_right _ _ hc'), ?_⟩
    push_cast; rw [hce, hce']; ring
  | smul r x _ hx =>
    obtain ⟨b, hb, c, hc, hce⟩ := hx
    obtain ⟨a, b', hb', hr⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_localizationAt_iff hq).1 r.2
    have hb'0 : (b' : K) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.coe_ne_zero_of_notMem hb'
    refine ⟨b' * b, fun h => (hq.mem_or_mem h).elim hb' hb, a * c, Ideal.mul_mem_left _ _ hc, ?_⟩
    push_cast
    change _ = (r : K) * x * _
    rw [hce, hr]
    field_simp

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialIdealNorm.monomialPowMemSpanLifts : MonomialPowMemSpanLifts.{u} := by
  intro k K _ _ _ p _ π U c H lf hlf hH
  classical
  set y : c.A := ∏ i, c.xA i ^ c.C.α i with hy
  obtain ⟨J, hJ⟩ : ∃ J : Ideal c.A, J = Ideal.span (H : Set c.A) := ⟨_, rfl⟩
  have hrad : y ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro q ⟨hJq, hq⟩
    have hR : localizationAt c.A q ∈ spec c.A := ⟨q, hq, rfl⟩
    have hyπ : (y : K) ∈ π (localizationAt c.A q) := by
      rw [c.pi _ hR]; exact Submodule.subset_span rfl
    obtain ⟨-, m, hm⟩ := hH _ hR hyπ
    have hset : ((fun a => ((a : c.A) : K)) '' (H : Set c.A)) = Subtype.val '' (H : Set c.A) := rfl
    unfold spanIn at hm; rw [hset, Submodule.span_span] at hm
    obtain ⟨b, hb, e, he, hee⟩ := exists_mul_mem_span_of_mem_span_localizationAt (z := (y : K) ^ m) hq (H : Set c.A) (SetLike.mem_coe.1 hm)
    have : y ^ m * b ∈ q := by
      have : y ^ m * b = e := by
        apply Subtype.ext; rw [hee]; simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
      rw [this]; exact hJq (hJ ▸ he)
    exact hq.mem_of_pow_mem m ((hq.mem_or_mem this).resolve_right hb)
  obtain ⟨M, hM⟩ := hrad
  rw [hJ] at hM
  have key : ∀ z ∈ Ideal.span (H : Set c.A), ∃ b : c.A → c.S,
      Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (∑ a ∈ H, b a * lf a) = c.fch.ι z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      refine ⟨fun a => if a = x then 1 else 0, ?_⟩
      have e : (∑ a ∈ H, (if a = x then (1 : c.S) else 0) * lf a) = lf x := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', if_pos (Finset.mem_coe.1 hx)]
      rw [e]; exact hlf x hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add, ha, hb]
    | smul r x _ hx =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨sr, hsr⟩ := Ideal.Quotient.mk_surjective (c.fch.ι r)
      refine ⟨fun h => sr * a h, ?_⟩
      have e : (∑ h ∈ H, sr * a h * lf h) = sr * ∑ h ∈ H, a h * lf h := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => by ring
      rw [e, map_mul, ha, hsr, smul_eq_mul, map_mul]
  obtain ⟨a, ha⟩ := key _ hM
  refine ⟨M, a, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ha, sub_eq_zero, hy]
  simp only [map_pow, map_prod, c.hx]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialIdealNorm
