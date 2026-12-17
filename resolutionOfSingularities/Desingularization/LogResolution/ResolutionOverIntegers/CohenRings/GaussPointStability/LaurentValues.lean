import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.isIntegral_of_le {A B : Subalgebra k K'} (hAB : A ≤ B) {x : K'} (hx : IsIntegral A x) : IsIntegral B x := by
  obtain ⟨q, hq, hqx⟩ := hx
  refine ⟨q.map (Subalgebra.inclusion hAB).toRingHom, hq.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hqx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.mem_laurentValues_of_isLaurentMonomial (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (c : ZariskiChart p F₀.π F₀.X) {χ : K'} (hχ : IsLaurentMonomial c X'.v χ) :
    χ ∈ laurentValues X' (away c.A (coordinateProduct c)) := by
  obtain ⟨a, b, ha0, rfl⟩ := hχ
  have e : (∏ i, (algebraMap K K' ((c.xA i : c.A) : K)) ^ a i) =
      algebraMap K K' (∏ i, coordinate c i ^ a i) := by
    rw [map_prod]; simp [coordinate, map_zpow₀]
  rw [e]
  refine algebraMap_mul_monomialValue_mem_laurentValues X' _ (prod_mem fun i _ => ?_) b
  by_cases hi : i ∈ c.C.xs
  · exact zpow_mem_of_mem_of_inv_mem (subalgebra_le_away hB c (coordinate_mem_subalgebra c i)) (coordinate_inv_mem_away hB c hi) _
  · rw [ha0 i hi, zpow_zero]; exact one_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.adjoin_union_le_laurentValues_away (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (c : ZariskiChart p F₀.π F₀.X) {E : Set K'}
    (hE : ∀ χ ∈ E, IsLaurentMonomial c X'.v χ) :
    Algebra.adjoin k (((mapToExtensionField (K' := K') c.A : Subalgebra k K') : Set K') ∪ E) ≤ laurentValues X' (away c.A (coordinateProduct c)) := by
  refine Algebra.adjoin_le ?_
  rintro z (hz | hz)
  · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hz
    have := algebraMap_mul_monomialValue_mem_laurentValues X' (away c.A (coordinateProduct c)) (subalgebra_le_away hB c ha) 0
    rw [monomialValue_zero, mul_one] at this
    exact this
  · exact mem_laurentValues_of_isLaurentMonomial hB c (hE z hz)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.exists_eq_chartElement_mul_of_mem_toricChart_of_mem_piece (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (c : ZariskiChart p F₀.π F₀.X) {E : Set K'}
    (hE : ∀ χ ∈ E, IsLaurentMonomial c X'.v χ) {h : K'} (hh : h ∈ toricChart c.A E) {d : Fin l → ℤ}
    (hd : h ∈ X'.F.G.pc d) : ∃ (s : c.A) (χ : K'), IsLaurentMonomial c X'.v χ ∧ h = chartElement (K' := K') c s * χ := by
  classical
  obtain ⟨g, hg⟩ := GradedPieceMonomials.exists_eq_algebraMap_mul_prod_var_of_mem_piece X' hd
  change h = algebraMap K K' g * monomialValue X' d at hg
  have hLc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away c.A (coordinateProduct c)) := (hB.away_chart c.chart (invertedElement_mem_subalgebra c) (invertedElement_ne_zero hB c)).1
  have hint : IsIntegral (laurentValues X' (away c.A (coordinateProduct c))) (algebraMap K K' g * monomialValue X' d) := by
    rw [← hg]
    exact isIntegral_of_le (adjoin_union_le_laurentValues_away hB c hE) (mem_normalization.1 hh)
  have hgL : g ∈ away c.A (coordinateProduct c) := hLc.2.2 g (isIntegral_of_isIntegral_mul_monomialValue X' _ hint)
  obtain ⟨n, hn⟩ := (hB.mem_away (invertedElement_mem_subalgebra c) (invertedElement_ne_zero hB c)).1 hgL
  obtain ⟨s, hs⟩ : ∃ s : c.A, s = ⟨_, hn⟩ := ⟨_, rfl⟩
  let a : Fin c.n → ℤ := fun i => if i ∈ c.C.xs then -(n : ℤ) else 0
  refine ⟨s, (∏ i, (algebraMap K K' ((c.xA i : c.A) : K)) ^ a i) * ∏ j, X'.v j ^ d j,
    ⟨a, d, fun i hi => if_neg hi, rfl⟩, ?_⟩
  have hy0 : algebraMap K K' (coordinateProduct c) ≠ 0 := (map_ne_zero_iff _ (algebraMap K K').injective).2 (invertedElement_ne_zero hB c)
  have e1 : (∏ i, (algebraMap K K' ((c.xA i : c.A) : K)) ^ a i) = (algebraMap K K' (coordinateProduct c)) ^ (-(n : ℤ)) := by
    have : ∀ i, (algebraMap K K' ((c.xA i : c.A) : K)) ^ a i =
        if i ∈ c.C.xs then (algebraMap K K' (coordinate c i)) ^ (-(n : ℤ)) else 1 := fun i => by
      simp only [a]; split_ifs <;> simp [coordinate]
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_zpow, coordinateProduct,
      map_prod]
  have e2 : chartElement (K' := K') c s = algebraMap K K' (coordinateProduct c) ^ n * algebraMap K K' g := by
    simp only [chartElement, hs, map_mul, map_pow]
  rw [hg, e1, e2, monomialValue]
  rw [zpow_neg, zpow_natCast]
  field_simp

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
