import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.CubeMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AdjoinQuotients
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
universe u
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

def cubeMonomials {r : ℕ} (e : Fin r → Kˣ) (μ : K'ˣ) : Fin (r + 1) → K'ˣ :=
  Fin.append (fun i => Units.map (algebraMap K K' : K →* K') (e i)) (fun _ : Fin 1 => μ)

theorem unitMonomial_cubeMonomials_append {r : ℕ} (e : Fin r → Kˣ) (μ : K'ˣ) (a : Fin r → ℤ) (b : Fin 1 → ℤ) :
    unitMonomial (cubeMonomials e μ) (Fin.append a b) = algebraMap K K' (unitMonomial e a) * (μ : K') ^ (b 0) := by
  rw [unitMonomial_eq_prod, unitMonomial_eq_prod, Fin.prod_univ_add, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [cubeMonomials, Fin.append_left, map_zpow₀]
  · simp [cubeMonomials, Fin.append_right]

theorem unitMonomial_cubeMonomials_extendByZero {r : ℕ} (e : Fin r → Kˣ) (μ : K'ˣ) (q : Fin r → ℤ) :
    unitMonomial (cubeMonomials e μ) (extendByZero r q) = algebraMap K K' (unitMonomial e q) := by
  rw [extendByZero_eq_append, unitMonomial_cubeMonomials_append]; simp

theorem unitMonomial_cubeMonomials_lastBasisVector {r : ℕ} (e : Fin r → Kˣ) (μ : K'ˣ) : unitMonomial (cubeMonomials e μ) (lastBasisVector r) = (μ : K') := by
  rw [lastBasisVector, unitMonomial_cubeMonomials_append, unitMonomial_zero]; simp

theorem unitMonomial_cubeMonomials_nsmul_sub_lastBasisVector {r : ℕ} (e : Fin r → Kˣ) (μ : K'ˣ) (α : Fin r → ℤ) (c₀ : ℕ) :
    unitMonomial (cubeMonomials e μ) (c₀ • extendByZero r α - lastBasisVector r) = algebraMap K K' (unitMonomial e α) ^ c₀ / (μ : K') := by
  rw [unitMonomial_sub, unitMonomial_nsmul, unitMonomial_cubeMonomials_extendByZero, unitMonomial_cubeMonomials_lastBasisVector]

theorem adjoin_cube_eq_adjoin_unit_pow_div {A : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hmem : ∀ a ∈ Q, unitMonomial e a ∈ A) (μ : K'ˣ) (α : Fin r → ℤ) (c₀ : ℕ) :
    Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
        {f | ∃ q ∈ cubeMonoid Q α c₀, f = unitMonomial (cubeMonomials e μ) q}) =
      Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
        {(μ : K'), algebraMap K K' (unitMonomial e α) ^ c₀ / (μ : K')}) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · induction hq using AddSubmonoid.closure_induction with
      | mem x hx =>
        rcases hx with ⟨q, hq, rfl⟩ | hx | hx
        · rw [unitMonomial_cubeMonomials_extendByZero]; exact Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField (hmem q hq)))
        · rw [Set.mem_singleton_iff.1 hx, unitMonomial_cubeMonomials_lastBasisVector]; exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
        · rw [Set.mem_singleton_iff.1 hx, unitMonomial_cubeMonomials_nsmul_sub_lastBasisVector]; exact Algebra.subset_adjoin (Or.inr (Or.inr rfl))
      | zero => rw [unitMonomial_zero]; exact Subalgebra.one_mem _
      | add x y _ _ hx hy => rw [unitMonomial_add]; exact Subalgebra.mul_mem _ hx hy
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx | hx)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · rw [hx, ← unitMonomial_cubeMonomials_lastBasisVector e μ]; exact Algebra.subset_adjoin (Or.inr ⟨_, lastBasisVector_mem_cubeMonoid Q α c₀, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hx, ← unitMonomial_cubeMonomials_nsmul_sub_lastBasisVector e μ α c₀]
      exact Algebra.subset_adjoin (Or.inr ⟨_, nsmul_extendByZero_sub_lastBasisVector_mem_cubeMonoid Q α c₀, rfl⟩)

theorem adjoin_pow_div_eq_of_eq_unitIn_mul {R : Subalgebra k K} {g m u : K} (hu : IsUnitIn R u) (hg : g = u * m) (μ : K') (c₀ : ℕ) :
    Algebra.adjoin k (((mapToExtensionField (K' := K') R : Subalgebra k K') : Set K') ∪ {μ, algebraMap K K' g ^ c₀ / μ}) =
      Algebra.adjoin k (((mapToExtensionField (K' := K') R : Subalgebra k K') : Set K') ∪ {μ, algebraMap K K' m ^ c₀ / μ}) := by
  have e1 : algebraMap K K' g ^ c₀ / μ = algebraMap K K' (u ^ c₀) * (algebraMap K K' m ^ c₀ / μ) := by
    rw [hg, map_mul, mul_pow, map_pow, mul_div_assoc]
  have e2 : algebraMap K K' m ^ c₀ / μ = algebraMap K K' (u⁻¹ ^ c₀) * (algebraMap K K' g ^ c₀ / μ) := by
    rw [e1, ← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hu.2.1, one_pow, map_one, one_mul]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx | hx)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · rw [hx]; exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
    · rw [Set.mem_singleton_iff.1 hx, e1]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField (R.pow_mem hu.1 c₀))))
        (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx | hx)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · rw [hx]; exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
    · rw [Set.mem_singleton_iff.1 hx, e2]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField (R.pow_mem hu.2.2 c₀))))
        (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))

theorem isLocalizationOf_mapToExtensionField {A R : Subalgebra k K} (h : IsLocalizationOf A R) : IsLocalizationOf (mapToExtensionField (K' := K') A) (mapToExtensionField (K' := K') R) := by
  refine ⟨Subalgebra.map_mono h.1, fun x hx => ?_⟩
  obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := h.2 r hr
  refine ⟨algebraMap K K' a, CubeVariety.algebraMap_mem_mapToExtensionField ha, algebraMap K K' b, CubeVariety.algebraMap_mem_mapToExtensionField hb,
    ⟨CubeVariety.algebraMap_mem_mapToExtensionField hbU.1, by simpa using hbU.2.1, by rw [← map_inv₀]; exact CubeVariety.algebraMap_mem_mapToExtensionField hbU.2.2⟩, ?_⟩
  show algebraMap K K' (a / b) = _
  rw [map_div₀]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
