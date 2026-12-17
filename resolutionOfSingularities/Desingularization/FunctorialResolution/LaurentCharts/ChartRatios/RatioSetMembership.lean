import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetMembership
universe u

section

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.inv_mem_chartRatioSet {𝔠 𝔞 IS : Ideal A} {𝔡 : Fin r → Ideal A} {d : ℕ} {h c s α : A} {δ : Fin r → A} :
    (algebraMap A (FractionRing A) h)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d h c s α δ := Or.inl (Or.inl (Or.inl (Or.inl rfl)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.div_mem_chartRatioSet_of_mem_multiplier {𝔠 𝔞 IS : Ideal A} {𝔡 : Fin r → Ideal A} {d : ℕ} {h c s α : A} {δ : Fin r → A} {y : A} (hy : y ∈ 𝔠) :
    algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) c ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d h c s α δ :=
  Or.inl (Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.div_mem_chartRatioSet_of_mem_boundaryIdeal {𝔠 𝔞 IS : Ideal A} {𝔡 : Fin r → Ideal A} {d : ℕ} {h c s α : A} {δ : Fin r → A} {y : A} (hy : y ∈ IS) :
    algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) s ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d h c s α δ :=
  Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.div_mem_chartRatioSet_of_mem_pow {𝔠 𝔞 IS : Ideal A} {𝔡 : Fin r → Ideal A} {d : ℕ} {h c s α : A} {δ : Fin r → A} (D : Fin r) {y : A}
    (hy : y ∈ 𝔞 ^ d) :
    algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) α ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d h c s α δ :=
  Or.inl (Or.inr ⟨D, y, hy, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.div_mem_chartRatioSet_of_mem_coordinateIdeal {𝔠 𝔞 IS : Ideal A} {𝔡 : Fin r → Ideal A} {d : ℕ} {h c s α : A} {δ : Fin r → A} (D : Fin r) {y : A}
    (hy : y ∈ 𝔡 D) :
    algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) (δ D) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d h c s α δ :=
  Or.inr ⟨D, y, hy, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.firstGenerator_div_mem_of_ratios (T : Subring (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (𝔠 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    (hspan : Submodule.span A (Set.range C.chartGenerator) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS))
    (i : Fin C.chartCount) (h c s α : A) (δ : Fin r → A) (hc : c ≠ 0) (hs : s ≠ 0) (hα : α ≠ 0)
    (hδ : ∀ D, δ D ≠ 0) (hcm : c ∈ 𝔠)
    (hcc : C.chartGenerator i = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h * ((algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α) *
        ((algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α) * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s)))
    (hO : ∀ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d h c s α δ, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r z ∈ T) (hu : ∀ D, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ ∈ T)
    (ht : ∀ D, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D) * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α)⁻¹ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 2 ∈ T) (j : Fin C.chartCount) :
    C.chartGenerator j * (C.chartGenerator i)⁻¹ ∈ T := by
  have hcT : ∀ y ∈ 𝔠, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c)⁻¹ ∈ T := fun y hy => by
    have := hO _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.div_mem_chartRatioSet_of_mem_multiplier hy); rwa [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_div] at this
  have hA : ∀ a : A, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a ∈ T := fun a => by
    have := hcT (a * c) (Ideal.mul_mem_left _ a hcm)
    rwa [map_mul, mul_inv_cancel_right₀ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero hc)] at this
  have hsT : ∀ y ∈ IS, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s)⁻¹ ∈ T := fun y hy => by
    have := hO _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.div_mem_chartRatioSet_of_mem_boundaryIdeal hy); rwa [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_div] at this
  have hpD : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D) d D ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hA (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (α * α) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D) := by
    intro D
    have ha' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (r := r) hα
    have hd' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (r := r) (hδ D)
    have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.monomialVariable_ne_zero (A := A) D
    have hαT : ∀ y ∈ 𝔞 ^ d, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α)⁻¹ ∈ T := fun y hy => by
      have := hO _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.div_mem_chartRatioSet_of_mem_pow D hy); rwa [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_div] at this
    have hδT : ∀ y ∈ 𝔡 D, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D))⁻¹ ∈ T := fun y hy => by
      have := hO _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.div_mem_chartRatioSet_of_mem_coordinateIdeal D hy); rwa [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_div] at this
    have Q2 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔞 ^ (2 * d)) ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hA (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α) := by
      rw [two_mul, pow_add]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_mul_le_ratioSubmodule T hA _ _ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_le_ratioSubmodule T hA _ _ hαT) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_le_ratioSubmodule T hA _ _ hαT)
    rw [map_mul]
    unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor
    simp only [Submodule.add_eq_sup]
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · refine Q2.trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mono T hA (mul_ne_zero ha' ha') ?_)
      rw [show algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α *
          (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ = (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ by field_simp]
      exact hu D
    · exact (mul_le_mul' Q2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.span_singleton_le_ratioSubmodule T hA _ _ (by rw [mul_inv_cancel₀ hm]; exact T.one_mem))).trans
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mul_le T hA _ _)
    · refine ((mul_le_mul' (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_mul_le_ratioSubmodule T hA _ _ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_le_ratioSubmodule T hA _ _ hαT) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_le_ratioSubmodule T hA _ _ hδT))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.span_singleton_le_ratioSubmodule T hA (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 3) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 3) (by rw [mul_inv_cancel₀ (pow_ne_zero 3 hm)]; exact T.one_mem))).trans
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mul_le T hA _ _)).trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mono T hA (mul_ne_zero (mul_ne_zero ha' hd') (pow_ne_zero 3 hm)) ?_)
      rw [show algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 3 *
          (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ =
          algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D) * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α)⁻¹ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 2 by field_simp]
      exact ht D
    · rw [show 𝔡 D ^ 2 = 𝔡 D * 𝔡 D from sq _]
      refine ((mul_le_mul' (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_mul_le_ratioSubmodule T hA _ _ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_le_ratioSubmodule T hA _ _ hδT) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_le_ratioSubmodule T hA _ _ hδT))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.span_singleton_le_ratioSubmodule T hA (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 4) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 4) (by rw [mul_inv_cancel₀ (pow_ne_zero 4 hm)]; exact T.one_mem))).trans
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mul_le T hA _ _)).trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mono T hA (mul_ne_zero (mul_ne_zero hd' hd') (pow_ne_zero 4 hm)) ?_)
      rw [show algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D) * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 4 *
          (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ =
          algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D) * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α)⁻¹ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 2 *
          (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D) * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α)⁻¹ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 2) * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ by field_simp]
      exact T.mul_mem (T.mul_mem (ht D) (ht D)) (hu D)
  have hE : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hA (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α) := by
    unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial
    exact (mul_le_mul' (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_le_ratioSubmodule T hA _ _ hcT) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.prod_le_ratioSubmodule_prod T hA _ _ hpD Finset.univ)).trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mul_le T hA _ _)
  have hV : _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial (r := r) α ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun D _ => mul_ne_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (mul_ne_zero hα hα)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.monomialVariable_ne_zero D)
  have he0 : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero hc) hV) (mul_ne_zero (mul_ne_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero hc) hV) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero hs))
  have hall : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule T hA (C.chartGenerator i) := by
    refine ((mul_le_mul' hE ((mul_le_mul' hE (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.coeIdeal_le_ratioSubmodule T hA _ _ hsT)).trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mul_le T hA _ _))).trans
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mul_le T hA _ _)).trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratioSubmodule_mono T hA he0 ?_)
    have := hO _ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.inv_mem_chartRatioSet
    rw [map_inv₀, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_algebraMap] at this
    rw [hcc, mul_inv, ← mul_assoc, mul_comm _ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h)⁻¹, mul_assoc, mul_inv_cancel₀ he0, mul_one]
    exact this
  have hj : C.chartGenerator j ∈ Submodule.span A (Set.range C.chartGenerator) := Submodule.subset_span ⟨j, rfl⟩
  rw [hspan] at hj
  exact hall hj

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.mul_inv_firstGenerator_mem_firstChart (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (i : Fin C.chartCount) {e : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (he : e ∈ Submodule.span A (Set.range C.chartGenerator)) : e * (C.chartGenerator i)⁻¹ ∈ C.chartAlgebra i := by
  have h1 : e * Ring.inverse (C.chartGenerator i) ∈ Algebra.adjoin A (Set.range (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
      (fun n => n * Ring.inverse (C.chartGenerator i)) '' Set.range C.chartGenerator) := by
    induction he using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
    | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hx a
  rw [← Ring.inverse_eq_inv, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData.chartAlgebra, _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (x := (⟨_, h1⟩ : Algebra.adjoin A _))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mul_monomialVariable_mem_weightedMonomialFactor (𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) {α : A} (hαm : α ∈ 𝔞 ^ d) (D : Fin r) :
    algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (α * α) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D) d D := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor
  simp only [Submodule.add_eq_sup]
  exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
    (Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mem_coeIdeal (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.mul_mem_pow_two_mul hαm hαm)) (Submodule.mem_span_singleton_self _))))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mul_prod_update_mem_weightedMonomialSubmodule (𝔠 𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) {c α : A} (hcm : c ∈ 𝔠) (hαm : α ∈ 𝔞 ^ d)
    (D0 : Fin r) (z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (hz : z ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D0) d D0) :
    algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * ∏ D, Function.update (fun D => algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (α * α) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D) D0 z D ∈
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule
  refine Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mem_coeIdeal hcm) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.prod_mem_prod_submodule _ _ (fun D => ?_) Finset.univ)
  rcases eq_or_ne D D0 with rfl | hD
  · rw [Function.update_self]; exact hz
  · rw [Function.update_of_ne hD]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mul_monomialVariable_mem_weightedMonomialFactor 𝔞 𝔡 d hαm D

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mul_vertexMonomial_mem_weightedMonomialSubmodule (𝔠 𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) {c α : A} (hcm : c ∈ 𝔠) (hαm : α ∈ 𝔞 ^ d) :
    algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial
  exact Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mem_coeIdeal hcm) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.prod_mem_prod_submodule _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mul_monomialVariable_mem_weightedMonomialFactor 𝔞 𝔡 d hαm) Finset.univ)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.vertexMonomial_ne_zero {α : A} (hα : α ≠ 0) : _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial (r := r) α ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun D _ => mul_ne_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (mul_ne_zero hα hα)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.monomialVariable_ne_zero D)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.prod_update_ratio_eq (h c s α : A) (hh : h ≠ 0) (hc : c ≠ 0) (hs : s ≠ 0) (hα : α ≠ 0) (D0 : Fin r) (z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :
    algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * (∏ D, Function.update (fun D => algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (α * α) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D) D0 z D) *
      (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s) *
      (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α *
        (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s)))⁻¹ =
      z * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (α * α) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D0)⁻¹ * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h)⁻¹ := by
  have hV := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.vertexMonomial_ne_zero (r := r) hα
  have hH := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (r := r) hh
  have hC := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (r := r) hc
  have hS := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (r := r) hs
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.prod_update_eq _ (fun D => mul_ne_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (mul_ne_zero hα hα)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.monomialVariable_ne_zero D)) D0 z]
  change _ * (_ * _ * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α) * _ * _ = _
  field_simp

end

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.ratios_mem_of_firstGenerator_div_mem (U : Subring (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (𝔠 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    (i : Fin C.chartCount) (h c s α : A) (δ : Fin r → A) (hh : h ≠ 0) (hc : c ≠ 0) (hs : s ≠ 0) (hα : α ≠ 0)
    (hδ : ∀ D, δ D ≠ 0) (hcm : c ∈ 𝔠) (hsm : s ∈ IS) (hαm : α ∈ 𝔞 ^ d)
    (hcc : C.chartGenerator i = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h * ((algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α) *
        ((algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α) * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s)))
    (hXU : ∀ e ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS), e * (C.chartGenerator i)⁻¹ ∈ U)
    (hAU : ∀ a : A, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a ∈ U)
    (htU : ∀ D, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D))⁻¹ * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ ^ 2 ∈ U) :
    (∀ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d h c s α δ, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.fractionRingToMonomialFractionField A r z ∈ U) ∧ ∀ D, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)⁻¹ ∈ U := by
  have hCV := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mul_vertexMonomial_mem_weightedMonomialSubmodule 𝔠 𝔞 𝔡 d hcm hαm
  have hCVS : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS :=
    Submodule.mul_mem_mul hCV (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mem_coeIdeal hsm)
  have hV := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.vertexMonomial_ne_zero (r := r) hα
  have hH := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (r := r) hh
  have hC := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (r := r) hc
  have hS := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (r := r) hs
  have ha' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (r := r) hα
  have hup : ∀ D0 z, z ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D0) d D0 →
      z * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (α * α) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D0)⁻¹ ∈ U := fun D0 z hz => by
    have h1 := hXU _ (Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mul_prod_update_mem_weightedMonomialSubmodule 𝔠 𝔞 𝔡 d hcm hαm D0 z hz) hCVS)
    rw [hcc, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.prod_update_ratio_eq h c s α hh hc hs hα D0 z] at h1
    have h2 := U.mul_mem h1 (hAU h)
    rwa [mul_assoc, inv_mul_cancel₀ hH, mul_one] at h2
  refine ⟨fun z hz => ?_, fun D0 => ?_⟩
  · rcases hz with ((((rfl | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨D0, y, hy, rfl⟩) | ⟨D0, y, hy, rfl⟩)
    · rw [map_inv₀, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_algebraMap]
      have h1 := hXU _ (Submodule.mul_mem_mul hCV hCVS)
      rw [hcc] at h1
      rwa [show algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s) *
        (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α *
          (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s)))⁻¹ = (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h)⁻¹ by
        field_simp] at h1
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_div]
      have h1 := U.mul_mem (hAU h) (hXU _ (Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mul_vertexMonomial_mem_weightedMonomialSubmodule 𝔠 𝔞 𝔡 d hy hαm) hCVS))
      rw [hcc] at h1
      rwa [show algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α *
        (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s) *
        (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α *
          (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s)))⁻¹) =
          algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c)⁻¹ by field_simp] at h1
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_div]
      have h1 := U.mul_mem (hAU h) (hXU _ (Submodule.mul_mem_mul hCV (Submodule.mul_mem_mul hCV (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mem_coeIdeal hy))))
      rw [hcc] at h1
      rwa [show algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α *
        (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y) *
        (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α *
          (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * _root_.Desingularization.FunctorialResolution.LaurentCharts.vertexMonomial α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s)))⁻¹) =
          algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s)⁻¹ by field_simp] at h1
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_div]
      have hz : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (α * y) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D0 ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D0) d D0 := by
        unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor
        simp only [Submodule.add_eq_sup]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mem_coeIdeal (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.mul_mem_pow_two_mul hαm hy)) (Submodule.mem_span_singleton_self _))))
      have h1 := hup D0 _ hz
      have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.monomialVariable_ne_zero (A := A) D0
      rwa [map_mul, map_mul, show algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D0 *
        (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D0)⁻¹ =
          algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α)⁻¹ by field_simp] at h1
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.fieldAlgebraMap_div]
      have hz : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (α * y) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D0 ^ 3 ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D0) d D0 := by
        unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor
        simp only [Submodule.add_eq_sup]
        exact Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mem_coeIdeal (Ideal.mul_mem_mul hαm hy)) (Submodule.mem_span_singleton_self _)))
      have h1 := U.mul_mem (hup D0 _ hz) (htU D0)
      have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.monomialVariable_ne_zero (A := A) D0
      have hd' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_ne_zero (r := r) (hδ D0)
      rwa [map_mul, map_mul, show algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D0 ^ 3 *
        (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D0)⁻¹ *
        (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D0))⁻¹ * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D0)⁻¹ ^ 2) =
          algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) y * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (δ D0))⁻¹ by field_simp] at h1
  · have hz : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (α * α) ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D0) d D0 := by
      unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor
      simp only [Submodule.add_eq_sup]
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.algebraMap_mem_coeIdeal (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.mul_mem_pow_two_mul hαm hαm))))
    have h1 := hup D0 _ hz
    have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.monomialVariable_ne_zero (A := A) D0
    rwa [map_mul, show algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α *
      (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) α * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D0)⁻¹ = (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D0)⁻¹ by field_simp] at h1

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetMembership
