import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.FormallyUnramifiedOverlaps
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusActionHomogeneousSubalgebra
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace ChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartAtlas.prod_pow_mem_piece_sum_smul {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K j) {r : ℕ}
    (x : Fin r → K) (w : Fin r → Fin j → ℤ) (hx : ∀ i, x i ∈ G.pc (w i)) (n : Fin r → ℕ) :
    ∏ i, x i ^ n i ∈ G.pc (∑ i, n i • w i) := by
  classical
  have hpow : ∀ (y : K) (v : Fin j → ℤ), y ∈ G.pc v → ∀ m : ℕ, y ^ m ∈ G.pc (m • v) := by
    intro y v hy m
    induction m with
    | zero => simpa using G.one
    | succ m ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hy
  have : ∀ s : Finset (Fin r), ∏ i ∈ s, x i ^ n i ∈ G.pc (∑ i ∈ s, n i • w i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using G.one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact G.mul _ _ _ _ (hpow _ _ (hx a) _) ih
  exact this Finset.univ

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {r₀ : ℕ} {KY : Type u} [Field KY] [Algebra kb KY]
  (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartAtlas.tiltCoord_mem_piece_torusWeight (k : Fin TD.r) : TD.tiltCoord k ∈ TD.T.Fb.G.pc (torusWeight l TD.r k) :=
  (TD.clauses.2.2.2.2.2.2.2.2.2.2.1 k).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartAtlas.reducedExponent_ne_zero (k : Fin TD.r) : Y.γ k ≠ 0 := by
  intro h0
  have h1 := TD.clauses.2.2.2.2.2.1 k
  rw [Y.hγ k, h0, mul_zero] at h1
  omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartAtlas.tiltEmbedding_tiltCoord_ne_zero (k : Fin TD.r) : Y.ib (TD.tiltCoord k) ≠ 0 := by
  have hm : 0 < Y.m := Y.good.2.2.2.2
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (Y.A ⟨0, hm⟩)
  have hR : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (Y.A ⟨0, hm⟩) P ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (Y.A ⟨0, hm⟩) := ⟨P, hP.isPrime, rfl⟩
  obtain ⟨h, h'⟩ := Y.hprime ⟨0, hm⟩ _ hR k
  intro h0
  rcases h' with h' | h'
  · exact h'.ne_zero (Subtype.ext h0)
  · exact h'.ne_zero (Subtype.ext h0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartAtlas.monomial_eq_prod_tiltEmbedding_pow : monomial Y = ∏ k, Y.ib (TD.tiltCoord k) ^ Y.γ k := by
  rw [monomial, map_prod]
  exact Finset.prod_congr rfl fun k _ => map_pow _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartAtlas.monomial_ne_zero : monomial Y ≠ 0 := by
  rw [monomial_eq_prod_tiltEmbedding_pow]
  exact Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (tiltEmbedding_tiltCoord_ne_zero Y k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartAtlas.monomial_pow_eq_tiltEmbedding_prod : monomial Y ^ r₀ = Y.ib (∏ k, TD.tiltCoord k ^ TD.α k) := by
  rw [monomial, ← map_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Y.hγ k, ← pow_mul, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartAtlas.isUnitIn_tiltEmbedding_tiltCoord_of_isUnitIn_monomial (R : Subalgebra kb KY) (hR : R ∈ Y.FY.X) (hu : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R (monomial Y)) (i : Fin TD.r) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R (Y.ib (TD.tiltCoord i)) := by
  classical
  rw [Y.FY_X] at hR
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hR
  have hA := ExistsInputOfAtlas.le_of_mem_spec ha
  have hXR : ∀ k, Y.ib (TD.tiltCoord k) ∈ R := fun k => by rw [← Y.hXA a k]; exact hA (Y.XA a k).2
  set Q := Y.ib (TD.tiltCoord i) ^ (Y.γ i - 1) * ∏ k ∈ Finset.univ.erase i, Y.ib (TD.tiltCoord k) ^ Y.γ k with hQ
  have hQR : Q ∈ R := R.mul_mem (R.pow_mem (hXR i) _) (R.prod_mem fun k _ => R.pow_mem (hXR k) _)
  have hTQ : monomial Y = Y.ib (TD.tiltCoord i) * Q := by
    rw [monomial_eq_prod_tiltEmbedding_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hQ, ← mul_assoc, ← pow_succ']
    congr 2
    have := reducedExponent_ne_zero Y i
    omega
  have hQ0 : Q ≠ 0 := by
    intro h0; apply monomial_ne_zero Y; rw [hTQ, h0, mul_zero]
  refine ⟨hXR i, tiltEmbedding_tiltCoord_ne_zero Y i, ?_⟩
  have : (Y.ib (TD.tiltCoord i))⁻¹ = Q * (monomial Y)⁻¹ := by
    rw [hTQ, mul_inv, ← mul_assoc, mul_comm Q, mul_assoc, mul_inv_cancel₀ hQ0, mul_one]
  rw [this]
  exact R.mul_mem hQR hu.2.2

end ChartAtlas

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
