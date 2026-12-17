import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.CoordinateValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.RegularityAtChartPrime

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.map_chartMap_monomial_ne_zero {p : ℕ} [Fact p.Prime] {n nB l N : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB] [CommRing S₁]
    {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : BaseLogLift p CB l C} (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) {F : Type u} [Field F]
    [CharZero F] (ℓ : S₁ →+* F) (hF : ℓ G.FFn = 0) : ℓ (G.ι₁ (∏ k, C.coord k ^ C.α k)) ≠ 0 := by
  intro h0'
  have hsp : ℓ (G.FFn - G.ι₁ (C.definingEquation p)) = 0 := (Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_mul, map_mul, h0', zero_mul, zero_mul]) : _ ≤ RingHom.ker ℓ) G.hFFmod
  rw [map_sub, hF, zero_sub, neg_eq_zero] at hsp
  have hp : ℓ (p : S₁) = 0 := by
    have : G.ι₁ (C.definingEquation p) = (p : S₁) - G.ι₁ (∏ k, C.coord k ^ C.α k) * G.ι₁ C.g := by
      simp only [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_natCast, map_mul]
    rw [this, map_sub, map_mul, h0', zero_mul, sub_zero] at hsp
    exact hsp
  rw [map_natCast] at hp
  exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hp

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.untiltFieldNorm_algebraMap_mk {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (w : WittVector p O) :
    untiltFieldNorm Vp ξ (algebraMap (UntiltRing Vp ξ) (UntiltField Vp ξ) (Ideal.Quotient.mk _ w)) = untiltNorm Vp ξ w := by
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp ξ hξ
  rw [hC.2.2.2.2.2.1, hC.1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.untiltNorm_teichmuller {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (c : O) :
    untiltNorm Vp ξ (WittVector.teichmuller p c) = Vp.v c :=
  (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).1 c
end

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {t : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N : ℕ} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
  {V : PointSpace k K'} {R : Subalgebra k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.monomial_mem_of_one_not_mem_pullback (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime]
    (R' : Subalgebra k K') (hR' : R' ∈ spec D.c.A)
    (hcorr : ∀ a : D.c.A, (a : K') ∈ nonUnitsIn R' ↔ D.c.fch.ι a ∈ u)
    (hZ : (1 : K') ∉ pullback X'.F.X X'.F.π R') :
    Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) (∏ j, D.c.C.coord j ^ D.c.C.α j) ∈ u := by
  rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent D.c, ← hcorr]
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.le_of_mem_spec hR' (∏ j, D.c.xA j ^ D.c.C.α j).2, fun hU => hZ ?_⟩
  rw [D.c.pi R' hR']
  exact Submodule.mem_span_singleton.2 ⟨⟨_, hU.2.2⟩, by exact inv_mul_cancel₀ hU.2.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.prime_mem_of_one_not_mem_pullback (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (u : Ideal (D.c.S ⧸ Ideal.span {D.c.C.definingEquation p})) [u.IsPrime]
    (R' : Subalgebra k K') (hR' : R' ∈ spec D.c.A)
    (hcorr : ∀ a : D.c.A, (a : K') ∈ nonUnitsIn R' ↔ D.c.fch.ι a ∈ u)
    (hZ : (1 : K') ∉ pullback X'.F.X X'.F.π R') :
    Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) (p : D.c.S) ∈ u := by
  have h : Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) (p : D.c.S) =
      Ideal.Quotient.mk _ (∏ j, D.c.C.coord j ^ D.c.C.α j) * Ideal.Quotient.mk _ D.c.C.g := by
    rw [← map_mul, Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  rw [h]
  exact Ideal.mul_mem_right _ _ (monomial_mem_of_one_not_mem_pullback D u R' hR' hcorr hZ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.coordinate_mem_boundaryMonoid (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (R' : Subalgebra k K') (hR' : R' ∈ spec D.c.A) (i : Fin D.c.n)
    (hi : i ∈ D.c.C.xs) (hne : ((D.c.xA i : D.c.A) : K') ≠ 0) :
    ((D.c.xA i : D.c.A) : K') ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R' := by
  have hAR : D.c.A ≤ R' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.le_of_mem_spec hR'
  refine ⟨hAR (D.c.xA i).2, hne, ?_⟩
  rw [D.c.pi R' hR']
  intro f hf
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
  obtain ⟨d, hd⟩ : D.c.xA i ∣ ∏ j, D.c.xA j ^ D.c.C.α j :=
    (dvd_pow_self _ (by have := D.c.C.α_pos i hi; omega)).trans
      (Finset.dvd_prod_of_mem (fun j => D.c.xA j ^ D.c.C.α j) (Finset.mem_univ i))
  refine ⟨R'.mul_mem a.2 (hAR (∏ j, D.c.xA j ^ D.c.C.α j).2), 1, ?_⟩
  rw [pow_one]
  refine Submodule.mem_span_singleton.2 ⟨a * ⟨_, hAR d.2⟩, ?_⟩
  change ((a : K') * ((d : D.c.A) : K')) * ((D.c.xA i : D.c.A) : K') =
    (a : K') * (((∏ j, D.c.xA j ^ D.c.C.α j : D.c.A)) : K')
  rw [hd, Subalgebra.coe_mul]
  ring
end

section
variable {k : Type u} [CommRing k] {K' : Type u} [Field K'] [Algebra k K'] {p : ℕ} [Fact p.Prime]
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.seminorm_apply_eq_of_isChartLift {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U)
    (ι : K →ₐ[k] K') (P : UntiltPoint Vp k K' t) (j : c.S →+* WittVector p O) (τ : Fin c.n → O)
    (hPl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c ι P j τ) (x : c.A) (s : c.S) (hs : Ideal.Quotient.mk _ s = c.fch.ι x) (a : O) (hja : j s = WittVector.teichmuller p a) :
    P.seminorm (ι (x : K)) = Vp.v a := by
  obtain ⟨h, he⟩ := hPl.2.2 x s hs
  rw [UntiltPoint.seminorm, dif_pos h, ← he, hja, untiltFieldNorm_algebraMap_mk Vp P.dist, untiltNorm_teichmuller Vp P.dist]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation
