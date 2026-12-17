import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductChartData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DominatingValuationSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.DvdIn
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace UnitInSpan

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_one_mem_spanIn {R : Subalgebra k K} {y : K} (hy : y ∈ R) (h : (1 : K) ∈ spanIn R {y}) : IsUnitIn R y := by
  unfold spanIn at h
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  have hr' : (r : K) * y = 1 := hr
  have hy0 : y ≠ 0 := by rintro rfl; simp at hr'
  refine ⟨hy, hy0, ?_⟩
  rw [show y⁻¹ = (r : K) from (eq_inv_of_mul_eq_one_left hr').symm]
  exact r.2

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {y : K} (h : IsUnitIn R y) : (1 : K) ∈ spanIn R {y} := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨⟨y⁻¹, h.2.2⟩, ?_⟩
  show y⁻¹ * y = 1
  exact inv_mul_cancel₀ h.2.1

end UnitInSpan

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.UnitInSpan in
theorem baseChartMeetsBoundary (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.BaseChartMeetsBoundary Vp Λ := by
  intro mt t K₀ KV _ _ _ _ _ _ l F₀ N X' V R D _ h1
  obtain ⟨P, hP, hR⟩ := D.mem
  have : IsLocalRing R := hR ▸ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isLocalRing_localizationAt hP
  have hcR : D.c.A ≤ R := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_of_mem_spec D.mem
  have hB : ∀ x ∈ D.cB.A, algebraMap K₀ KV x ∈ R := by
    intro x hx
    obtain ⟨a', ha', -⟩ := D.hΦ ⟨x, hx⟩ _ (Ideal.Quotient.mk_surjective (D.cB.fch.ι ⟨x, hx⟩)).choose_spec
    exact ha' ▸ hcR a'.2
  let f : D.cB.A →+* R := ((algebraMap K₀ KV).comp D.cB.A.val.toRingHom).codRestrict R fun x => hB x x.2
  have hq : ((IsLocalRing.maximalIdeal R).comap f).IsPrime := Ideal.IsPrime.comap _
  have hmem : localizationAt D.cB.A ((IsLocalRing.maximalIdeal R).comap f) ∈ spec D.cB.A := ⟨_, hq, rfl⟩
  refine ⟨_, hmem, fun h => h1 ?_⟩
  rw [D.cB.pi _ hmem] at h
  rw [D.c.pi _ D.mem]
  apply one_mem_spanIn_of_isUnitIn
  have hU := isUnitIn_of_one_mem_spanIn (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_of_mem_spec hmem (∏ i, D.cB.xA i ^ D.cB.C.α i).2) h
  have hU' : IsUnitIn R (algebraMap K₀ KV ((∏ i, D.cB.xA i ^ D.cB.C.α i : D.cB.A) : K₀)) := by
    have hu : IsUnit (f (∏ i, D.cB.xA i ^ D.cB.C.α i)) := by
      by_contra hn; exact (CoordinateHyperplane.isUnitIn_localizationAt_iff hq _).1 hU hn
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hb' : algebraMap K₀ KV ((∏ i, D.cB.xA i ^ D.cB.C.α i : D.cB.A) : K₀) * (b : KV) = 1 := congrArg Subtype.val hb
    exact ⟨hB _ (Subtype.property _), left_ne_zero_of_mul_eq_one hb', by rw [inv_eq_of_mul_eq_one_right hb']; exact b.2⟩
  obtain ⟨a', ha', e⟩ := D.hΦ (∏ i, D.cB.xA i ^ D.cB.C.α i) (∏ i, D.cB.C.coord i ^ D.cB.C.α i)
    (by simp only [map_prod, map_pow, D.cB.hx])
  rw [D.B.L.hπ] at e
  have hm := (D.c.fch.modπ 1).2 a' ⟨D.B.L.wπ, by rw [e, pow_one]; rfl⟩
  rw [pow_one] at hm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
  rw [← ha', ← hc, Subalgebra.coe_mul] at hU'
  have h0 := mul_ne_zero_iff.1 hU'.2.1
  refine ⟨hcR (Subtype.property _), h0.2, ?_⟩
  have := mul_mem (hcR c.2) hU'.2.2
  rwa [mul_inv, mul_inv_cancel_left₀ h0.1] at this
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
