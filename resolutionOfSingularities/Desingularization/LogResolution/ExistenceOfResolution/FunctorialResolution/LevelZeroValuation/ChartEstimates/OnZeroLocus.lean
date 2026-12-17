import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.OffZeroLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart.LevelZeroCharts
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.OnZeroLocus
section

open NNReal
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.monomial_ne_zero_of_charZero {p : ℕ} [Fact p.Prime] {n nB l N : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB] [CommRing S₁]
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) {F : Type u} [Field F]
    [CharZero F] (ℓ : S₁ →+* F) (hF : ℓ G.FFn = 0) : ℓ (G.ι₁ (∏ k, C.coord k ^ C.α k)) ≠ 0 := by
  intro h0'
  have hsp := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.map_eq_zero_of_mem_span_range ℓ _ (fun i => by rw [map_mul, map_mul, h0', zero_mul, zero_mul]) G.hFFmod
  rw [map_sub, hF, zero_sub, neg_eq_zero] at hsp
  have hp : ℓ (p : S₁) = 0 := by
    have : G.ι₁ (C.equation p) = (p : S₁) - G.ι₁ (∏ k, C.coord k ^ C.α k) * G.ι₁ C.g := by
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_natCast, map_mul]
    rw [this, map_sub, map_mul, h0', zero_mul, sub_zero] at hsp
    exact hsp
  rw [map_natCast] at hp
  exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hp

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.untiltFieldNorm_mk {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (w : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) (Ideal.Quotient.mk _ w)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ w := by
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp ξ hξ
  rw [hC.2.2.2.2.2.1, hC.1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.untiltNorm_teichmuller {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (c : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (WittVector.teichmuller p c) = Vp.v c :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).1 c
end

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'}
  {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'} {R : Subalgebra k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.monomial_mem_on_zeroLocus (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart p F₀ X' V R) (u : Ideal (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) [u.IsPrime]
    (R' : Subalgebra k K') (hR' : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.chart.A)
    (hcorr : ∀ s, ((D.chart.σ s : D.chart.A) : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R' ↔ Ideal.Quotient.mk _ s ∈ u)
    (hZ : (1 : K') ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R') :
    Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}) (∏ j, D.chart.C.coord j ^ D.chart.C.α j) ∈ u := by
  rw [← hcorr]
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.le_of_mem_spec hR' (D.chart.σ _).2, fun hU => hZ ?_⟩
  rw [D.chart.pi R' hR']
  exact Submodule.mem_span_singleton.2 ⟨⟨_, hU.2.2⟩, by exact inv_mul_cancel₀ hU.2.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.prime_mem_on_zeroLocus (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart p F₀ X' V R) (u : Ideal (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) [u.IsPrime]
    (R' : Subalgebra k K') (hR' : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.chart.A)
    (hcorr : ∀ s, ((D.chart.σ s : D.chart.A) : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R' ↔ Ideal.Quotient.mk _ s ∈ u)
    (hZ : (1 : K') ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R') :
    Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}) (p : D.chart.S) ∈ u := by
  have h : Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}) (p : D.chart.S) =
      Ideal.Quotient.mk _ (∏ j, D.chart.C.coord j ^ D.chart.C.α j) * Ideal.Quotient.mk _ D.chart.C.g := by
    rw [← map_mul, Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  rw [h]
  exact Ideal.mul_mem_right _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.monomial_mem_on_zeroLocus D u R' hR' hcorr hZ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.coordinate_mem_monomials (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart p F₀ X' V R) (R' : Subalgebra k K') (hR' : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.chart.A) (i : Fin D.chart.n)
    (hi : i ∈ D.chart.C.xs) (hne : ((D.chart.σ (D.chart.C.coord i) : D.chart.A) : K') ≠ 0) :
    ((D.chart.σ (D.chart.C.coord i) : D.chart.A) : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) R' := by
  have hAR : D.chart.A ≤ R' := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.le_of_mem_spec hR'
  refine ⟨hAR (D.chart.σ _).2, hne, ?_⟩
  rw [D.chart.pi R' hR']
  intro f hf
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
  obtain ⟨d, hd⟩ : D.chart.C.coord i ∣ ∏ j, D.chart.C.coord j ^ D.chart.C.α j :=
    (dvd_pow_self _ (by have := D.chart.C.α_pos i hi; omega)).trans
      (Finset.dvd_prod_of_mem (fun j => D.chart.C.coord j ^ D.chart.C.α j) (Finset.mem_univ i))
  refine ⟨R'.mul_mem a.2 (hAR (D.chart.σ _).2), 1, ?_⟩
  rw [pow_one]
  refine Submodule.mem_span_singleton.2 ⟨a * ⟨_, hAR (D.chart.σ d).2⟩, ?_⟩
  change ((a : K') * ((D.chart.σ d : D.chart.A) : K')) * ((D.chart.σ (D.chart.C.coord i) : D.chart.A) : K') =
    (a : K') * ((D.chart.σ (∏ j, D.chart.C.coord j ^ D.chart.C.α j) : D.chart.A) : K')
  rw [hd, map_mul, Subalgebra.coe_mul]
  ring
end

section
variable {k : Type u} [CommRing k] {K' : Type u} [Field K'] [Algebra k K'] {p : ℕ} [Fact p.Prime]
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.pointValuation_of_lift {K : Type u} [Field K] [Algebra k K] {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U)
    (ι : K →ₐ[k] K') (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K') (j : c.S →+* WittVector p O) (τ : Fin c.n → O)
    (hPl : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c ι P j τ) (s : c.S) (a : O) (hja : j s = WittVector.teichmuller p a) :
    P.seminorm (ι ((c.σ s : c.A) : K)) = Vp.v a := by
  obtain ⟨h, he⟩ := hPl.2.2 s
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm, dif_pos h, ← he, hja, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.untiltFieldNorm_mk Vp P.dist, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.untiltNorm_teichmuller Vp P.dist]
end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.OnZeroLocus
