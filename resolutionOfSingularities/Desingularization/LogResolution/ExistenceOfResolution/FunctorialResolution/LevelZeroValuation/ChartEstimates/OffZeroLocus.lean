import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.ReductionMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart.LevelZeroCharts
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.ChartValuation
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.NormalizedBlowupMembership
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.OffZeroLocus
section

open NNReal
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.valuation_eq_one_of_inv_mem {L : Type u} [Field L] {W : ValuationSubring L} {y : L} (h0 : y ≠ 0) (hy : y ∈ W)
    (hi : y⁻¹ ∈ W) : W.valuation y = 1 :=
  (W.valuation_eq_one_iff ⟨y, hy⟩).mp (IsUnit.of_mul_eq_one (⟨_, hi⟩ : W) (Subtype.ext (mul_inv_cancel₀ h0)))

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'}
  {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'} {R : Subalgebra k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.fractionMap_range (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart p F₀ X' V R) {S₁ : Type u} [CommRing S₁] (G₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p D.baseLift N S₁) (g₀ : S₁)
    [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]
    (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
    (hψ : ∀ sB, T (algebraMap K K' ((D.baseChart.σ sB : D.baseChart.A) : K)) =
        algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB))))
    (hv : ∀ a, T (X'.v a) = algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.baseLift.v a))))) :
    ∀ a ∈ Algebra.adjoin k ((algebraMap K K' '' (D.baseChart.A : Set K)) ∪ Set.range X'.v),
      ∃ x : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀), T a = algebraMap _ _ x := by
  have hA : ∀ y ∈ D.baseChart.A, ∃ x : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀),
      T (algebraMap K K' y) = algebraMap _ _ x := by
    intro y hy
    obtain ⟨sB, hsB⟩ := D.baseChart.surj ⟨y, hy⟩
    have : y = ((D.baseChart.σ sB : D.baseChart.A) : K) := by rw [hsB]
    rw [this, hψ sB]
    exact ⟨_, rfl⟩
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, hy, rfl⟩ | ⟨b, rfl⟩
    · exact hA y hy
    · rw [hv b]; exact ⟨_, rfl⟩
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply k K K' r]
    exact hA _ (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by rw [map_mul, ha, hb, map_mul]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.mem_of_off_zeroLocus (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart p F₀ X' V R) {S₁ : Type u} [CommRing S₁] (G₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p D.baseLift N S₁) (g₀ : S₁)
    (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G₀ g₀ = 1) [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]
    (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
    (hψ : ∀ sB, T (algebraMap K K' ((D.baseChart.σ sB : D.baseChart.A) : K)) =
        algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ψ sB))))
    (hv : ∀ a, T (X'.v a) = algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.baseLift.v a)))))
    (u : Ideal (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) [u.IsPrime] (R' : Subalgebra k K')
    (hcorr : ∀ s, ((D.chart.σ s : D.chart.A) : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R' ↔ Ideal.Quotient.mk _ s ∈ u)
    (W : ValuationSubring (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))))
    (hW1 : ∀ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀), y ∉ u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg) →
      algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x / algebraMap _ _ y ∈ W)
    (hden : ∀ h ∈ R', ∃ a ∈ Algebra.adjoin k ((algebraMap K K' '' (D.baseChart.A : Set K)) ∪ Set.range X'.v),
      ∃ s ∈ Algebra.adjoin k ((algebraMap K K' '' (D.baseChart.A : Set K)) ∪ Set.range X'.v), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' s ∧ h = a / s) :
    ∀ h ∈ R', T h ∈ W := by
  intro h hh
  obtain ⟨a, ha, s, hs, hU, rfl⟩ := hden h hh
  obtain ⟨xa, hxa⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.fractionMap_range D G₀ g₀ T hψ hv a ha
  obtain ⟨xs, hxs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.fractionMap_range D G₀ g₀ T hψ hv s hs
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.fractionMap_compat D G₀ g₀ hg T hψ hv s xs 1 (by rw [map_one, mul_one, hxs])
  rw [map_one, map_one, mul_one] at hc
  obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg xs)
  have hσ : ((D.chart.σ s' : D.chart.A) : K') = s := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.reductionMap_mk, hs', hc]
  have hxq : xs ∉ u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg) := by
    intro hm
    rw [Ideal.mem_comap, ← hs', ← hcorr, hσ] at hm
    exact hm.2 hU
  rw [map_div₀, hxa, hxs]
  exact hW1 xa xs hxq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.coordinate_isUnit_off_zeroLocus (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart p F₀ X' V R) (R' : Subalgebra k K') (hR' : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.chart.A)
    (hZ : (1 : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R') (i : Fin D.chart.n) (hi : i ∈ D.chart.C.xs) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' ((D.chart.σ (D.chart.C.coord i) : D.chart.A) : K') := by
  have hAR : D.chart.A ≤ R' := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.le_of_mem_spec hR'
  rw [D.chart.pi R' hR'] at hZ
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hZ
  have hr' : (r : K') * ((D.chart.σ (∏ j, D.chart.C.coord j ^ D.chart.C.α j) : D.chart.A) : K') = 1 := hr
  have hm0 : ((D.chart.σ (∏ j, D.chart.C.coord j ^ D.chart.C.α j) : D.chart.A) : K') ≠ 0 := right_ne_zero_of_mul_eq_one hr'
  have hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' ((D.chart.σ (∏ j, D.chart.C.coord j ^ D.chart.C.α j) : D.chart.A) : K') :=
    ⟨hAR (D.chart.σ _).2, hm0, by rw [← eq_inv_of_mul_eq_one_left hr']; exact r.2⟩
  obtain ⟨d, hd⟩ : D.chart.C.coord i ∣ ∏ j, D.chart.C.coord j ^ D.chart.C.α j :=
    (dvd_pow_self _ (by have := D.chart.C.α_pos i hi; omega)).trans
      (Finset.dvd_prod_of_mem (fun j => D.chart.C.coord j ^ D.chart.C.α j) (Finset.mem_univ i))
  have hmt : ((D.chart.σ (∏ j, D.chart.C.coord j ^ D.chart.C.α j) : D.chart.A) : K') =
      ((D.chart.σ d : D.chart.A) : K') * ((D.chart.σ (D.chart.C.coord i) : D.chart.A) : K') := by
    rw [hd, map_mul, Subalgebra.coe_mul, mul_comm]
  rw [hmt] at hm
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_of_mul_right hm (hAR (D.chart.σ d).2) (hAR (D.chart.σ _).2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.valuation_of_off_zeroLocus (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.LevelZeroChart p F₀ X' V R) {S₁ : Type u} [CommRing S₁] (G₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p D.baseLift N S₁) (g₀ : S₁)
    (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G₀ g₀ = 1) [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))]
    (T : K' →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
    (u : Ideal (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) [u.IsPrime] (R' : Subalgebra k K') (hR' : R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.chart.A)
    (hcorr : ∀ s, ((D.chart.σ s : D.chart.A) : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R' ↔ Ideal.Quotient.mk _ s ∈ u)
    (W : ValuationSubring (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))))
    (hW1 : ∀ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀), y ∉ u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg) →
      algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))) x / algebraMap _ _ y ∈ W)
    (hin : ∀ h ∈ R', T h ∈ W) (hZ : (1 : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R') (i : Fin D.chart.n) (hi : i ∈ D.chart.C.xs) :
    W.valuation (T ((D.chart.σ (D.chart.C.coord i) : D.chart.A) : K')) =
      W.valuation (algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
        (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.chart.C.coord i))))) := by
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.coordinate_isUnit_off_zeroLocus D R' hR' hZ i hi
  have hx : algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
      (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (D.chart.C.coord i))) ∉ u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg) := by
    rw [Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_structureMap, ← hcorr]
    exact fun h => h.2 hU
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ChartValuation.valuation_algebraMap_eq_one_of_not_mem (IsFractionRing.injective _ _) hW1 _ hx]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.valuation_eq_one_of_inv_mem ((map_ne_zero_iff _ T.injective).2 hU.2.1) (hin _ hU.1) ?_
  rw [← map_inv₀]
  exact hin _ hU.2.2

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LevelZeroValuation.ChartEstimates.OffZeroLocus
