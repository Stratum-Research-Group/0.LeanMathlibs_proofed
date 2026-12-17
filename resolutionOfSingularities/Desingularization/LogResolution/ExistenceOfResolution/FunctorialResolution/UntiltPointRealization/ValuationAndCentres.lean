import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.CentreOfCompatibleMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UniqueDominationSupport
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ValuationAndCentres
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.chartNorm_le_one' {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (y : WittVector p O ⧸ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ y ≤ 1 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.1 x

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
  {k Kf : Type u} [CommRing k] [Field Kf] [Algebra k Kf] [Algebra k (WittVector p O)] (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k Kf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_eq_norm_of_mem {z : Kf} (hz : z ∈ P.R) : P.seminorm z = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp P.ξ (P.η ⟨z, hz⟩) : ℝ) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm, dif_pos hz]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_mul {a b : Kf} (ha : a ∈ P.R) (hb : b ∈ P.R) : P.seminorm (a * b) = P.seminorm a * P.seminorm b := by
  have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_eq_norm_of_mem P ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_eq_norm_of_mem P hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_eq_norm_of_mem P (mul_mem ha hb)]
  have : P.η ⟨a * b, mul_mem ha hb⟩ = P.η ⟨a, ha⟩ * P.η ⟨b, hb⟩ := by
    rw [← map_mul]; rfl
  rw [this, hCy.2.2.1]; push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_add_le_max {a b : Kf} (ha : a ∈ P.R) (hb : b ∈ P.R) : P.seminorm (a + b) ≤ max (P.seminorm a) (P.seminorm b) := by
  have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_eq_norm_of_mem P ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_eq_norm_of_mem P hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_eq_norm_of_mem P (add_mem ha hb)]
  have : P.η ⟨a + b, add_mem ha hb⟩ = P.η ⟨a, ha⟩ + P.η ⟨b, hb⟩ := by
    rw [← map_add]; rfl
  rw [this]
  have := hCy.2.2.2.1 (P.η ⟨a, ha⟩) (P.η ⟨b, hb⟩)
  exact_mod_cast this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_zero : P.seminorm 0 = 0 := by
  have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_eq_norm_of_mem P (zero_mem _)]
  have : P.η ⟨0, zero_mem _⟩ = 0 := map_zero _
  rw [this, (hCy.2.2.2.2.1 0).2 rfl]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_one : P.seminorm 1 = 1 := by
  have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_eq_norm_of_mem P (one_mem _)]
  have : P.η ⟨1, one_mem _⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) 1 := by rw [map_one]; exact map_one _
  rw [this, hCy.2.2.2.2.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.untiltRingNorm_eq_quotientUntiltNorm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_one Vp P.ξ P.dist]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_nonneg (z : Kf) : 0 ≤ P.seminorm z := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm; split_ifs <;> simp

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationSubalgebra : Subalgebra k Kf where
  carrier := {z | z ∈ P.R ∧ P.seminorm z ≤ 1}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_mul P ha.1 hb.1]; exact mul_le_one₀ ha.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_nonneg P _) hb.2⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_add_le_max P ha.1 hb.1).trans (max_le ha.2 hb.2)⟩
  algebraMap_mem' c := by
    refine ⟨P.R.algebraMap_mem c, ?_⟩
    have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_eq_norm_of_mem P (P.R.algebraMap_mem c)]
    have : P.η ⟨algebraMap k Kf c, P.R.algebraMap_mem c⟩ = algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) c := P.η.commutes c
    rw [this, IsScalarTower.algebraMap_apply k (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ), hCy.2.2.2.2.2.1,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.untiltRingNorm_eq_quotientUntiltNorm]
    exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.chartNorm_le_one' Vp P.ξ P.dist _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.inv_mem_of_valuation_eq_one {z : Kf} (hz : z ∈ P.R) (h1 : P.seminorm z = 1) : z ≠ 0 ∧ z⁻¹ ∈ P.R ∧ P.seminorm z⁻¹ = 1 := by
  have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  have hne : P.η ⟨z, hz⟩ ≠ 0 := by
    intro h0
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_eq_norm_of_mem P hz, h0, (hCy.2.2.2.2.1 0).2 rfl] at h1
    norm_num at h1
  have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R z := by
    by_contra hn; exact hne ((P.ker ⟨z, hz⟩).2 hn)
  obtain ⟨-, hz0, hinv⟩ := hU
  refine ⟨hz0, hinv, ?_⟩
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_mul P hz hinv
  rw [mul_inv_cancel₀ hz0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_one, h1, one_mul] at this
  exact this.symm

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.maximalIdealValuationSubalgebra : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationSubalgebra P) where
  carrier := {z | P.seminorm (z : Kf) < 1}
  add_mem' {a b} ha hb := lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_add_le_max P a.2.1 b.2.1) (max_lt ha hb)
  zero_mem' := by show P.seminorm 0 < 1; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_zero]; exact one_pos
  smul_mem' c {z} hz := by
    show P.seminorm ((c : Kf) * (z : Kf)) < 1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_mul P c.2.1 z.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_nonneg P _) c.2.2) hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.maximalIdealValuationSubalgebra_isPrime : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.maximalIdealValuationSubalgebra P).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 ?_, fun {a b} hab => ?_⟩
  · show ¬ P.seminorm ((1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationSubalgebra P) : Kf) < 1
    rw [show ((1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationSubalgebra P) : Kf) = 1 from rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_one]; exact lt_irrefl _
  · by_contra hn
    simp only [not_or] at hn
    have ha : P.seminorm (a : Kf) = 1 := le_antisymm a.2.2 (not_lt.1 hn.1)
    have hb : P.seminorm (b : Kf) = 1 := le_antisymm b.2.2 (not_lt.1 hn.2)
    have : P.seminorm ((a : Kf) * (b : Kf)) < 1 := hab
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_mul P a.2.1 b.2.1, ha, hb, one_mul] at this
    exact lt_irrefl _ this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationSubalgebra_mem_spec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationSubalgebra P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationSubalgebra P) := by
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.maximalIdealValuationSubalgebra P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.maximalIdealValuationSubalgebra_isPrime P, ?_⟩
  apply le_antisymm
  · intro z hz
    exact Algebra.subset_adjoin (Set.mem_union_left _ hz)
  refine Algebra.adjoin_le (Set.union_subset (fun z hz => hz) ?_)
  rintro x ⟨b, hb, rfl⟩
  have h1 : P.seminorm (b : Kf) = 1 := le_antisymm b.2.2 (not_lt.1 hb)
  obtain ⟨-, hinv, hv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.inv_mem_of_valuation_eq_one P b.2.1 h1
  exact ⟨hinv, hv.le⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.dominates_of_isCentre {R : Subalgebra k Kf} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationSubalgebra P) R := by
  refine ⟨fun z hz => ⟨h.1 hz, (h.2 z hz).1⟩, fun f ⟨hfR, hfn⟩ => ?_⟩
  have hlt : P.seminorm f < 1 := ((h.2 f hfR).2).2 hfn
  refine ⟨⟨h.1 hfR, hlt.le⟩, fun ⟨hfO, hf0, hinv⟩ => ?_⟩
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_mul P hfO.1 hinv.1
  rw [mul_inv_cancel₀ hf0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_one] at this
  have : P.seminorm f * P.seminorm f⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_nonneg P _) hinv.2) hlt
  linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isCentre_unique [FaithfulSMul k Kf] {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k Kf) (x y : S)
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point x)) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point y)) : x = y :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.dominatesUniquePoint k Kf S M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationSubalgebra P) x y (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationSubalgebra_mem_spec P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.dominates_of_isCentre P hx) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.dominates_of_isCentre P hy)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ValuationAndCentres
