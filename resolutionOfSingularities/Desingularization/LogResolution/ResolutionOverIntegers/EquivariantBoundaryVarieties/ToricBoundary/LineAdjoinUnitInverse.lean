import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AdjoinLineMonoid
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem unitMonomial_neg {d : ℕ} (e : Fin d → K'ˣ) (a : Fin d → ℤ) : unitMonomial e (-a) = (unitMonomial e a)⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [← unitMonomial_add, neg_add_cancel, unitMonomial_zero])

theorem unitMonomial_cubeMonomials_sub_extendByZero {d : ℕ} (e : Fin d → Kˣ) (Tu : K'ˣ) (r : ℕ) (q₁ : Fin d → ℤ) :
    unitMonomial (cubeMonomials e Tu) (r • lastBasisVector d - extendByZero d q₁) = (Tu : K') ^ r / algebraMap K K' (unitMonomial e q₁) := by
  rw [unitMonomial_sub, unitMonomial_nsmul, unitMonomial_cubeMonomials_lastBasisVector, unitMonomial_cubeMonomials_extendByZero]

theorem adjoin_line_eq_adjoin_unit_inv {A : Subalgebra k K} {d : ℕ} {e : Fin d → Kˣ} {Q : AddSubmonoid (Fin d → ℤ)}
    (hmem : ∀ a ∈ Q, unitMonomial e a ∈ A) {w : K} (hw : w ∈ A) (hw' : w⁻¹ ∈ A) (hw0 : w ≠ 0) (Tu : K'ˣ)
    (v : Fin (d + 1) → ℤ) :
    Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
        {f | ∃ q ∈ adjoinLineMonoid Q v, f = unitMonomial (cubeMonomials e Tu) q}) =
      Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
        {algebraMap K K' w * unitMonomial (cubeMonomials e Tu) v, (algebraMap K K' w * unitMonomial (cubeMonomials e Tu) v)⁻¹}) := by
  have hw0' : algebraMap K K' w ≠ 0 := by simpa using hw0
  have hv0 := unitMonomial_ne_zero (cubeMonomials e Tu) v
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · induction hq using AddSubmonoid.closure_induction with
      | mem x hx =>
        rcases hx with ⟨q, hq, rfl⟩ | hx | hx
        · rw [unitMonomial_cubeMonomials_extendByZero]; exact Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField (hmem q hq)))
        · rw [Set.mem_singleton_iff.1 hx]
          have : unitMonomial (cubeMonomials e Tu) v = algebraMap K K' w⁻¹ * (algebraMap K K' w * unitMonomial (cubeMonomials e Tu) v) := by
            rw [map_inv₀]; field_simp
          have h2 : algebraMap K K' w * unitMonomial (cubeMonomials e Tu) v ∈
              Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
                {algebraMap K K' w * unitMonomial (cubeMonomials e Tu) v, (algebraMap K K' w * unitMonomial (cubeMonomials e Tu) v)⁻¹}) :=
            Algebra.subset_adjoin (Or.inr (Or.inl rfl))
          have h1 : algebraMap K K' w⁻¹ ∈
              Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
                {algebraMap K K' w * unitMonomial (cubeMonomials e Tu) v, (algebraMap K K' w * unitMonomial (cubeMonomials e Tu) v)⁻¹}) :=
            Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField hw'))
          have hm := Subalgebra.mul_mem _ h1 h2
          rwa [← this] at hm
        · rw [Set.mem_singleton_iff.1 hx, unitMonomial_neg]
          have : (unitMonomial (cubeMonomials e Tu) v)⁻¹ = algebraMap K K' w * (algebraMap K K' w * unitMonomial (cubeMonomials e Tu) v)⁻¹ := by
            field_simp
          rw [this]
          exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField hw)))
            (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))
      | zero => rw [unitMonomial_zero]; exact Subalgebra.one_mem _
      | add x y _ _ hx hy => rw [unitMonomial_add]; exact Subalgebra.mul_mem _ hx hy
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx | hx)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · rw [hx]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField hw)))
        (Algebra.subset_adjoin (Or.inr ⟨v, mem_adjoinLineMonoid_self Q v, rfl⟩))
    · rw [Set.mem_singleton_iff.1 hx, mul_inv, ← map_inv₀, ← unitMonomial_neg]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField hw')))
        (Algebra.subset_adjoin (Or.inr ⟨-v, neg_mem_adjoinLineMonoid Q v, rfl⟩))
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem away_le_away_mul (hB : ChartAxioms k) {A : Subalgebra k K} {d b : K} (hd : d ∈ A) (hb : b ∈ A) (hb0 : b ≠ 0) :
    away A d ≤ away A (d * b) := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | hx)
  · exact AwayLocalization.le_away _ _ hx
  · rw [Set.mem_singleton_iff.1 hx]
    by_cases hd0 : d = 0
    · rw [hd0, inv_zero]; exact Subalgebra.zero_mem _
    · have : d⁻¹ = b * (d * b)⁻¹ := by field_simp
      rw [this]; exact Subalgebra.mul_mem _ (AwayLocalization.le_away _ _ hb) (AwayLocalization.inv_mem_away _ _)

theorem exists_isUnitIn_subset_away (hB : ChartAxioms k) {A R : Subalgebra k K} (hloc : IsLocalizationOf A R) (s : Finset K) (hs : ↑s ⊆ (R : Set K)) :
    ∃ d ∈ A, IsUnitIn R d ∧ ↑s ⊆ (away A d : Set K) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, LogRegularLocus.isUnitIn_one R, by simp⟩
  | insert x s hx ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨d, hdA, hdU, hsd⟩ := ih hs.2
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc.2 x hs.1
    refine ⟨d * b, A.mul_mem hdA hb, LogRegularLocus.isUnitIn_mul hdU hbU, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    refine ⟨?_, hsd.trans (away_le_away_mul hB hdA hb hbU.2.1)⟩
    refine (hB.mem_away (A.mul_mem hdA hb) (mul_ne_zero hdU.2.1 hbU.2.1)).2 ⟨1, ?_⟩
    rw [pow_one, mul_assoc, mul_div_cancel₀ _ hbU.2.1]; exact A.mul_mem hdA ha
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
