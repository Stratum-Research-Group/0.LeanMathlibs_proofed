import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GradedDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotientSupplement
section

universe w w'

variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
  {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.quotientInverse_eq_zero_of_mem_span (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) {z : S₁}
    (hz : z ∈ Ideal.span (Set.range fun i => G.ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * G.bv i)) : G.r z = 0 := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.map_eq_zero_of_mem_span_range G.r _ (fun i => ?_) hz
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.quotientInverse_structureMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.quotientInverse_var, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.exists_quotientInverse_eq_mk_and_sub_eval_mem_span (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (z : S₁) : ∃ y : MvPolynomial (Fin nB) S, G.r z = Ideal.Quotient.mk _ y ∧
    z - MvPolynomial.eval₂Hom G.ι₁ G.bv y ∈ Ideal.span (Set.range fun i => G.ι₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.baseMonomialPow p B N) * G.bv i) := by
  obtain ⟨y, hy⟩ := G.c3 z
  refine ⟨y, ?_, hy⟩
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.quotientInverse_eq_zero_of_mem_span G hy
  rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.quotientInverse_eval₂Hom, sub_eq_zero] at h1
  exact h1

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotientSupplement
