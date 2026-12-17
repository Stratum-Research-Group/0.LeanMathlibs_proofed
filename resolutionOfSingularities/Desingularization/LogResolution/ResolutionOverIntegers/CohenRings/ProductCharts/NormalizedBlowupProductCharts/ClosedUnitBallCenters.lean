import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ProductBlowupContraction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePointCenter
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ValuativePointCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection

namespace ProductChartBlowup

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace CenterOnProductPullback

theorem isCentredAt_of_dominates {k K : Type u} [CommRing k] [Field K] [Algebra k K] {w : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K}
    {S R : Subalgebra k K} (hS : w.IsCentredAt S) (hd : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates S R) : w.IsCentredAt R := by
  refine ⟨hd.1.trans hS.1, fun f hf => ⟨(hS.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hS.2 f (hd.1 hf)).2]
  constructor
  · intro hn hu
    exact hn ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hn
    exact (hd.2 ⟨hf, hn⟩).2

theorem isCenteredAt_comap_of_hasCenter {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]
    (ib : Kb →ₐ[kb] K) {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} {w : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb} (hR : w.R = ζ.R.comap ib)
    (hv : ∀ f, w.v f = ζ.v (ib f)) {R : Subalgebra kb K} (hc : ζ.HasCenterOn R) : w.IsCentredAt (R.comap ib) := by
  refine ⟨fun x hx => by rw [hR]; exact hc.1 hx, fun f hf => ?_⟩
  have hf' : ib f ∈ R := hf
  obtain ⟨h1, h2⟩ := hc.2 _ hf'
  refine ⟨by rw [hv f]; exact h1, ?_⟩
  rw [hv f, h2]
  apply not_congr
  constructor
  · rintro ⟨-, h0, hi⟩
    refine ⟨hf, fun h => h0 (by rw [h, map_zero]), ?_⟩
    show ib f⁻¹ ∈ R
    rw [map_inv₀]
    exact hi
  · rintro ⟨-, h0, hi⟩
    refine ⟨hf', fun h => h0 ((map_eq_zero ib).1 h), ?_⟩
    rw [← map_inv₀]
    exact hi

theorem point_eq_comap_and_toFun_eq_of_isRestriction {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {kb Kb K : Type u} [Field kb]
    [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] (ib : Kb →ₐ[kb] K) {z : TiltPoint Vp kb K} {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K}
    {τ : TiltPoint Vp kb Kb} {w : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb} (hz : LiesOverSeminormPoint z ζ) (hτ : TiltPointRestriction.IsRestriction ib z τ) (hw : τ.LiesOver w) :
    w.R = ζ.R.comap ib ∧ ∀ f, w.v f = ζ.v (ib f) := by
  refine ⟨by rw [hw.1, hτ.1, hz.1], fun f => ?_⟩
  rw [hw.2, hz.2]
  unfold TiltPoint.seminorm
  by_cases hf : f ∈ τ.R
  · have hf' : ib f ∈ z.R := by rw [hτ.1] at hf; exact hf
    rw [dif_pos hf, dif_pos hf', hτ.2 f hf hf']
  · have hf' : ib f ∉ z.R := by rw [hτ.1] at hf; exact hf
    rw [dif_neg hf, dif_neg hf']

def closedUnitBall {k K : Type u} [Field k] [Field K] [Algebra k K] (ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) : Subalgebra k K where
  carrier := {x | x ∈ ζ.R ∧ ζ.v x ≤ 1}
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [ζ.mul _ ha.1 _ hb.1]; nlinarith [ζ.nonneg a, ζ.nonneg b, ha.2, hb.2]⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, (ζ.add _ ha.1 _ hb.1).trans (max_le ha.2 hb.2)⟩
  algebraMap_mem' := fun c => ⟨ζ.R.algebraMap_mem c, ζ.triv c⟩

theorem mem_closedUnitBall_iff {k K : Type u} [Field k] [Field K] [Algebra k K] {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K} {x : K} :
    x ∈ closedUnitBall ζ ↔ x ∈ ζ.R ∧ ζ.v x ≤ 1 := Iff.rfl

end CenterOnProductPullback

end ProductChartBlowup

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection
