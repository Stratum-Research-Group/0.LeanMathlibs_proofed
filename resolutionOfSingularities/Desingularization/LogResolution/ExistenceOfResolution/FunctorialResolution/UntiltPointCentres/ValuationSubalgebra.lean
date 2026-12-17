import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UniqueDominationSupport
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ValuationSubalgebra
universe u

open AlgebraicGeometry CategoryTheory NNReal

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {f : K} (h : f ∈ P.R) : P.seminorm f = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp P.ξ (P.η ⟨f, h⟩) : ℝ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm; rw [dif_pos h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_mul (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {f g : K} (hf : f ∈ P.R) (hg : g ∈ P.R) : P.seminorm (f * g) = P.seminorm f * P.seminorm g := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem P hf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem P hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem P (P.R.mul_mem hf hg)]
  have : (⟨f * g, P.R.mul_mem hf hg⟩ : P.R) = ⟨f, hf⟩ * ⟨g, hg⟩ := rfl
  rw [this, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_mul Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.dist]; push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_add_le_max (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {f g : K} (hf : f ∈ P.R) (hg : g ∈ P.R) : P.seminorm (f + g) ≤ max (P.seminorm f) (P.seminorm g) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem P hf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem P hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem P (P.R.add_mem hf hg)]
  have : (⟨f + g, P.R.add_mem hf hg⟩ : P.R) = ⟨f, hf⟩ + ⟨g, hg⟩ := rfl
  rw [this, map_add]
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_add_le_max Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.dist (P.η ⟨f, hf⟩) (P.η ⟨g, hg⟩)
  exact_mod_cast this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_one (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) : P.seminorm 1 = 1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem P P.R.one_mem]
  have : (⟨1, P.R.one_mem⟩ : P.R) = 1 := rfl
  rw [this, map_one, ← map_one (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.dist, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_one Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.dist]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_nonneg (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (f : K) : 0 ≤ P.seminorm f := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm; split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_zero_iff_not_isUnit (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {f : K} (h : f ∈ P.R) : P.seminorm f = 0 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R f := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem P h, ← P.ker ⟨f, h⟩]
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_eq_zero_iff Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.dist]
  exact_mod_cast Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_zero (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) : P.seminorm 0 = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem P P.R.zero_mem]
  have : (⟨0, P.R.zero_mem⟩ : P.R) = 0 := rfl
  rw [this, map_zero]
  have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_eq_zero_iff Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.dist (0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)).mpr rfl
  rw [this]; simp

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuationSubalgebraOf (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (hk : ∀ c : k, algebraMap k K c ∈ P.R ∧ P.seminorm (algebraMap k K c) ≤ 1) : Subalgebra k K where
  carrier := {f | f ∈ P.R ∧ P.seminorm f ≤ 1}
  mul_mem' := fun {a b} ha hb => ⟨P.R.mul_mem ha.1 hb.1, by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_mul P ha.1 hb.1]; exact mul_le_one₀ ha.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_nonneg P b) hb.2⟩
  one_mem' := ⟨P.R.one_mem, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_one P).le⟩
  add_mem' := fun {a b} ha hb => ⟨P.R.add_mem ha.1 hb.1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_add_le_max P ha.1 hb.1).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨P.R.zero_mem, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_zero P).le.trans zero_le_one⟩
  algebraMap_mem' := hk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.inv_mem_of_valuation_eq_one (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {f : K} (h : f ∈ P.R) (h1 : P.seminorm f = 1) :
    f ≠ 0 ∧ f⁻¹ ∈ P.R ∧ P.seminorm f⁻¹ = 1 := by
  have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R f := by
    by_contra hn
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_zero_iff_not_isUnit P h] at hn
    rw [hn] at h1; exact zero_ne_one h1
  refine ⟨hu.2.1, hu.2.2, ?_⟩
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_mul P h hu.2.2
  rw [mul_inv_cancel₀ hu.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_one, h1, one_mul] at this
  exact this.symm

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.maximalIdealOf (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (hk : ∀ c : k, algebraMap k K c ∈ P.R ∧ P.seminorm (algebraMap k K c) ≤ 1) : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuationSubalgebraOf P hk) where
  carrier := {f | P.seminorm (f : K) < 1}
  add_mem' := fun {a b} ha hb => by
    show P.seminorm ((a : K) + b) < 1
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_add_le_max P a.2.1 b.2.1).trans_lt (max_lt ha hb)
  zero_mem' := by show P.seminorm 0 < 1; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_zero]; norm_num
  smul_mem' := fun c x hx => by
    show P.seminorm ((c : K) * x) < 1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_mul P c.2.1 x.2.1]
    exact (mul_le_of_le_one_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_nonneg P _) c.2.2).trans_lt hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.maximalIdealOf_isPrime (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (hk : ∀ c : k, algebraMap k K c ∈ P.R ∧ P.seminorm (algebraMap k K c) ≤ 1) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.maximalIdealOf P hk).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have : (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuationSubalgebraOf P hk) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.maximalIdealOf P hk := h ▸ Submodule.mem_top
    change P.seminorm 1 < 1 at this
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_one] at this; exact lt_irrefl _ this
  · change P.seminorm ((a : K) * b) < 1 at hab
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_mul P a.2.1 b.2.1] at hab
    by_contra hn
    rw [not_or] at hn
    change ¬ P.seminorm (a : K) < 1 ∧ ¬ P.seminorm (b : K) < 1 at hn
    have h1 : P.seminorm a = 1 := le_antisymm a.2.2 (not_lt.mp hn.1)
    have h2 : P.seminorm b = 1 := le_antisymm b.2.2 (not_lt.mp hn.2)
    rw [h1, h2, one_mul] at hab; exact lt_irrefl _ hab

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuationSubalgebraOf_mem_spec (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (hk : ∀ c : k, algebraMap k K c ∈ P.R ∧ P.seminorm (algebraMap k K c) ≤ 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuationSubalgebraOf P hk ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuationSubalgebraOf P hk) := by
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.maximalIdealOf P hk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.maximalIdealOf_isPrime P hk, le_antisymm (fun f hf => Algebra.subset_adjoin (Set.mem_union_left _ hf)) ?_⟩
  refine Algebra.adjoin_le ?_
  rintro f (hf | ⟨b, hb, rfl⟩)
  · exact hf
  · have hb1 : P.seminorm (b : K) = 1 := le_antisymm b.2.2 (not_lt.mp hb)
    obtain ⟨-, hinv, hv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.inv_mem_of_valuation_eq_one P b.2.1 hb1
    exact ⟨hinv, hv.le⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.dominates_valuationSubalgebraOf (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (hk : ∀ c : k, algebraMap k K c ∈ P.R ∧ P.seminorm (algebraMap k K c) ≤ 1)
    {R : Subalgebra k K} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuationSubalgebraOf P hk) R := by
  refine ⟨fun f hf => ⟨hR.1 hf, (hR.2 f hf).1⟩, ?_⟩
  rintro f ⟨hfR, hnu⟩
  have hlt : P.seminorm f < 1 := (hR.2 f hfR).2.mpr hnu
  refine ⟨⟨hR.1 hfR, hlt.le⟩, fun hu => ?_⟩
  obtain ⟨-, hne, hinv⟩ := hu
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_mul P (hR.1 hfR) hinv.1
  rw [mul_inv_cancel₀ hne, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_one] at this
  have h2 : P.seminorm f * P.seminorm f⁻¹ < 1 := by
    calc P.seminorm f * P.seminorm f⁻¹ ≤ P.seminorm f * 1 := mul_le_mul_of_nonneg_left hinv.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_nonneg P f)
      _ = P.seminorm f := mul_one _
      _ < 1 := hlt
  rw [← this] at h2; exact lt_irrefl _ h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isCentre_unique [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K)
    {x y : S} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point x)) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point y)) : x = y := by
  have hk : ∀ c : k, algebraMap k K c ∈ P.R ∧ P.seminorm (algebraMap k K c) ≤ 1 := fun c =>
    ⟨hx.1 ((M.point x).algebraMap_mem c), (hx.2 _ ((M.point x).algebraMap_mem c)).1⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.dominatesUniquePoint k K S M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuationSubalgebraOf P hk) x y (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuationSubalgebraOf_mem_spec P hk) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.dominates_valuationSubalgebraOf P hk hx) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.dominates_valuationSubalgebraOf P hk hy)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ValuationSubalgebra
