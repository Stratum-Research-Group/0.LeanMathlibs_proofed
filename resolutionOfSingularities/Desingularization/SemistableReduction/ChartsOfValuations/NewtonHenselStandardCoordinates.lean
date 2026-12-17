import Desingularization.SemistableReduction.ChartsOfValuations.NewtonHenselDerivation
import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.LocalMonomialization

universe u

namespace Desingularization.SemistableReduction.Charts.IntegralPolynomials

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem logNormalizer_mem (C : MonomialChart w K) (i : C.CoordinateIndex) : C.logNormalizer i ∈ C.R := by
  rcases i with i | i
  · exact (C.x_mem i).1
  · simp only [MonomialChart.logNormalizer, Sum.elim_inr]; exact C.R.one_mem

theorem prod_monomialCoordinates_pow_ne_zero (C : MonomialChart w K) (a : Fin C.r → ℕ) : ∏ l, C.x l ^ a l ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (C.monomialCoordinates_ne_zero l)

theorem exists_coordinates_eq_mul_prod_pow_of_isDominatedBy (hM : Desingularization.SemistableReduction.Charts.ChartMonomialProperties k Ω w) {C C' : MonomialChart w K} (hle : C.R ≤ C'.R) (hLE : C.IsDominatedBy C')
    (i : C.CoordinateIndex) : ∃ (u : Ω) (a : Fin C'.r → ℕ), u ∈ C'.R ∧ C.coordinates i = u * ∏ l, C'.x l ^ a l ∧
      C.logNormalizer i / ∏ l, C'.x l ^ a l ∈ C'.R ∧ w (C.logNormalizer i / ∏ l, C'.x l ^ a l) = 1 := by
  rcases i with l | i
  · obtain ⟨e, he, he1, b, hb⟩ := hLE.2 l
    have e0 : e ≠ 0 := by rintro rfl; simp at he1
    have hne : ∏ i, C'.x i ^ b i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C'.monomialCoordinates_ne_zero i)
    have hmem : ∏ i, C'.x i ^ b i ∈ C'.R := by
      have : ∏ i, C'.x i ^ b i = e⁻¹ * C.x l := by rw [hb]; field_simp
      rw [this]; exact mul_mem (C'.inv_mem he he1) (hle (C.x_mem l).1)
    have hb0 := (hM K C').1 b hmem
    have hpow : ∏ i, C'.x i ^ b i = ∏ i, C'.x i ^ (b i).toNat :=
      Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, Int.toNat_of_nonneg (hb0 i)]
    have hne' := prod_monomialCoordinates_pow_ne_zero C' (fun i => (b i).toNat)
    refine ⟨e, fun i => (b i).toNat, he, ?_, ?_, ?_⟩
    · show C.x l = _; rw [hb, hpow]
    · show C.x l / _ ∈ C'.R; rw [hb, hpow, mul_div_assoc, div_self hne', mul_one]; exact he
    · show w (C.x l / _) = 1; rw [hb, hpow, mul_div_assoc, div_self hne', mul_one]; exact he1
  · refine ⟨C.coordinates (.inr i), 0, hle (C.coordinates_mem _), by simp, by simp [MonomialChart.logNormalizer], by simp [MonomialChart.logNormalizer]⟩

def standardCoordinates (C : MonomialChart w K) (θ : Ω) : Unit ⊕ C.CoordinateIndex → Ω := Sum.elim (fun _ => θ) C.coordinates

theorem exists_eq_aeval_div_aeval {C : MonomialChart w K} {θ : Ω}
    (hR : C.R = localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range C.coordinates)))) {f : Ω} (hf : f ∈ C.R) :
    ∃ g h : MvPolynomial (Unit ⊕ C.CoordinateIndex) k, f = aeval (standardCoordinates C θ) g / aeval (standardCoordinates C θ) h ∧
      w (aeval (standardCoordinates C θ) h) = 1 := by
  have hA : Algebra.adjoin k (insert θ (Set.range C.coordinates)) = (aeval (standardCoordinates C θ)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, standardCoordinates, Set.Sum.elim_range, Set.range_const, Set.insert_eq]
  rw [hR] at hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
  rw [hA] at hg hh
  obtain ⟨g', rfl⟩ := hg
  obtain ⟨h', rfl⟩ := hh
  exact ⟨g', h', rfl, h1⟩

variable {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0)

theorem valuation_eq_one_of_mul_eq_one {R : Subalgebra k Ω} (P : R →ₐ[k] F) (hP1 : ∀ f, v (P f) ≤ 1) (f g : R) (hfg : f * g = 1) :
    v (P f) = 1 := by
  have : v (P f) * v (P g) = 1 := by rw [← map_mul, ← map_mul, hfg, map_one, map_one]
  exact (Desingularization.SemistableReduction.Charts.NewtonLemma.eq_one_and_eq_one_of_mul_eq_one (hP1 f) (hP1 g) this).1

end Desingularization.SemistableReduction.Charts.IntegralPolynomials
