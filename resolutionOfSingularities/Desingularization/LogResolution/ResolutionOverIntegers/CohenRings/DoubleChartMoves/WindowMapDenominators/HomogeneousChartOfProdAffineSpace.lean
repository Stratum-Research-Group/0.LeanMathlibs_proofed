import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.HomogeneousFractionsAndCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BasePointFractions
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousBaseChart
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousAdjoin end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousAdjoin

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

universe u

namespace hbase
end hbase

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.HomogeneousAdjoin Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.existsHomogeneousChartOfProdAffineSpace (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ExistsHomogeneousChartOfProdAffineSpace k := by
  intro K K' _ _ _ _ _ _ p _ F₀ l X' cB R R0 hloc hcB hR0 hdom
  have := isLocalRing_of_isUnitIn_add hloc
  obtain ⟨A, hA, hAX, hR0s⟩ := hR0
  set A0' := Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ Set.range X'.v) with hA0'
  set generatedSubalgebra := Algebra.adjoin k ((algebraMap K K' '' (cB.A : Set K)) ∪ Set.range X'.v) with hA0
  have hup : ∀ a ∈ A, algebraMap K K' a ∈ A0' := fun a ha =>
    Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))
  have hAR : ∀ a ∈ A, algebraMap K K' a ∈ R := fun a ha =>
    hdom.1 (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_of_mem_spec hR0s (hup a ha))
  refine ⟨A0', ⟨?_, ?_, ?_⟩, ?_, fun R' hR' => ⟨A, hA, hAX, hR'⟩, hR0s, ?_⟩
  · rw [hA0', Algebra.adjoin_union, Algebra.adjoin_eq]
    exact (hA.1.map (IsScalarTower.toAlgHom k K K')).sup
      (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  · intro x
    have hx : x ∈ IntermediateField.adjoin K (Set.range X'.v) := by rw [X'.gen]; trivial
    obtain ⟨r, hr, s, hs, hxrs⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
    by_cases hs0 : s = 0
    · exact ⟨0, A0'.zero_mem, 1, A0'.one_mem, one_ne_zero, by rw [hxrs, hs0, div_zero, zero_div]⟩
    obtain ⟨d1, hd1, hd10, h1⟩ := exists_ne_zero_mul_mem_adjoin_of_mem_adjoin A hA.2.1 X'.v hr
    obtain ⟨d2, hd2, hd20, h2⟩ := exists_ne_zero_mul_mem_adjoin_of_mem_adjoin A hA.2.1 X'.v hs
    have hd1' : algebraMap K K' d1 ≠ 0 := (map_ne_zero _).2 hd10
    have hd2' : algebraMap K K' d2 ≠ 0 := (map_ne_zero _).2 hd20
    refine ⟨algebraMap K K' d2 * (algebraMap K K' d1 * r), A0'.mul_mem (hup _ hd2) h1,
      algebraMap K K' d1 * (algebraMap K K' d2 * s), A0'.mul_mem (hup _ hd1) h2,
      mul_ne_zero hd1' (mul_ne_zero hd2' hs0), ?_⟩
    rw [hxrs]; field_simp
  · exact integrallyClosedAdjoinIndependent k K K' A X'.v X'.indep X'.gen hA.2.2
  · refine isHomogeneous_adjoin X'.F.G _ ?_ ?_
    · rintro t (ht | ⟨i, rfl⟩)
      · obtain ⟨a, -, rfl⟩ := Subalgebra.mem_map.1 ht
        exact ⟨0, X'.deg0 a⟩
      · exact ⟨_, X'.degv i⟩
    · intro r
      rw [IsScalarTower.algebraMap_apply k K K' r]
      exact X'.deg0 _
  · intro x hx l' hxl
    obtain ⟨T, c, hc, hxT⟩ := exists_eq_sum_monomial_of_mem_adjoin A X'.v hx
    have hw : Function.Injective (fun (e : Fin l →₀ ℕ) (i : Fin l) => (e i : ℤ)) := fun e₁ e₂ h =>
      Finsupp.ext fun i => by have := congrFun h i; simpa using this
    have hmono : ∀ (a : K) (e : Fin l →₀ ℕ), algebraMap K K' a * ∏ i, X'.v i ^ e i ∈
        X'.F.G.pc (fun i => (e i : ℤ)) := fun a e => by
      have := X'.F.G.mul _ _ _ _ (X'.deg0 a) (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.prod_var_pow_mem_piece X' e)
      rwa [zero_add] at this
    rcases eq_zero_or_eq_summand_of_mem_piece X'.F.G T _ hw _ (fun e _ => hmono (c e) e) hxl hxT with h0 | ⟨e, -, hwe, hxe⟩
    · refine ⟨0, generatedSubalgebra.zero_mem, 1, generatedSubalgebra.one_mem, Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_one R, by rw [h0, zero_div], 0,
        Submodule.zero_mem _, X'.F.G.one⟩
    have heq : localizationAt A (comapMaximalIdeal A R hAR) = localizationAt cB.A (comapMaximalIdeal cB.A R hcB) :=
      separatedDominatedUnique K F₀.X (comapBase (K := K) R) _ _ F₀.var (comapBase_isUnitIn_or_of_isUnitIn_add hloc)
        (hAX ⟨_, comapMaximalIdeal_isPrime A R hAR, rfl⟩) (cB.sub ⟨_, comapMaximalIdeal_isPrime cB.A R hcB, rfl⟩)
        (dominates_localizationAt_comapMaximalIdeal A R hAR) (dominates_localizationAt_comapMaximalIdeal cB.A R hcB)
    have h1 : c e ∈ localizationAt cB.A (comapMaximalIdeal cB.A R hcB) := heq ▸ Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_localizationAt A _ (hc e)
    obtain ⟨α, τ, hτ, hce⟩ := (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.mem_localizationAt_iff (comapMaximalIdeal_isPrime cB.A R hcB)).1 h1
    have hα : algebraMap K K' α ∈ generatedSubalgebra := Algebra.subset_adjoin (Or.inl ⟨α, α.2, rfl⟩)
    have hτ0 : algebraMap K K' τ ∈ generatedSubalgebra := Algebra.subset_adjoin (Or.inl ⟨τ, τ.2, rfl⟩)
    have hm : (∏ i, X'.v i ^ e i) ∈ generatedSubalgebra :=
      generatedSubalgebra.prod_mem fun i _ => generatedSubalgebra.pow_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) _
    refine ⟨algebraMap K K' α * ∏ i, X'.v i ^ e i, generatedSubalgebra.mul_mem hα hm, algebraMap K K' τ, hτ0,
      not_mem_comapMaximalIdeal_iff.1 hτ, ?_, 0, ?_, X'.deg0 _⟩
    · rw [hxe, hce, map_div₀]; ring
    · rw [add_zero, ← hwe]; exact hmono _ _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
