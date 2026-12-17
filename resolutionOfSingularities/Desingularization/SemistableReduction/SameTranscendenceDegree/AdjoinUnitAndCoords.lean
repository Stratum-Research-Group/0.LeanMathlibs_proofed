import Desingularization.SemistableReduction.SameTranscendenceDegree.AdmissibleStateCenter
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.UnitAndCoordinateAdjunction
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem prod_lt_one_of_forall_lt_one {r : ℕ} (hr : 0 < r) (f : Fin r → ℝ≥0) (h : ∀ i, f i < 1) : ∏ i, f i < 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  rw [Fin.prod_univ_succ]
  exact mul_lt_one_of_nonneg_of_lt_one_left (zero_le) (h 0)
    (Finset.prod_le_one' fun i _ => (h _).le)

theorem isIntegral_of_mem_adjoin_of_isIntegral (F : IntermediateField k Ω) (T : Set Ω) (hT : ∀ t ∈ T, IsIntegral F t) :
    ∀ a ∈ IntermediateField.adjoin k T, IsIntegral F a := by
  intro a ha
  have hle : IntermediateField.adjoin k T ≤ (algebraicClosure F Ω).restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 fun t ht => (mem_algebraicClosure_iff' (F := F)).2 (hT t ht)
  exact (mem_algebraicClosure_iff' (F := F)).1 (hle ha)

theorem coeff_specializeCoeffs_mem_adjoin {ι : Type} (G : (MvPolynomial ι k)[X]) (t : ι → Ω) (i : ℕ) :
    (specializeCoeffs G t).coeff i ∈ Algebra.adjoin k (Set.range t) := by
  rw [specializeCoeffs, coeff_map, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem isIntegral_of_root_specializeCoeffs_of_monic (F : IntermediateField k Ω) {ι : Type} (G : (MvPolynomial ι k)[X]) (t : ι → Ω)
    (hG : G.Monic) (ht : Algebra.adjoin k (Set.range t) ≤ F.toSubalgebra) {θ : Ω}
    (hθ : (specializeCoeffs G t).eval θ = 0) : IsIntegral F θ := by
  have hm : (specializeCoeffs G t).Monic := hG.map _
  exact PotentialDecrease.isIntegral_of_mem_roots hm.ne_zero (fun i => ht (coeff_specializeCoeffs_mem_adjoin G t i))
    ((mem_roots hm.ne_zero).2 hθ)

theorem zpow_mem_of_mem_of_inv_mem {R : Subalgebra k Ω} {f : Ω} (hf : f ∈ R) (hf' : f⁻¹ ∈ R) (n : ℤ) : f ^ n ∈ R := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem hf n
  · rw [zpow_negSucc, ← inv_pow]; exact pow_mem hf' _

abbrev adjoinUnitAndCoords {r : ℕ} (ζ : Ω) (x' : Fin r → Ω) : Subalgebra k Ω :=
  Algebra.adjoin k (insert ζ (insert ζ⁻¹ (Set.range x')))

theorem valuation_le_one_of_mem_adjoinUnitAndCoords (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {r : ℕ} {ζ : Ω} {x' : Fin r → Ω} (hζ : w ζ = 1)
    (hx : ∀ i, w (x' i) < 1) : ∀ f ∈ (adjoinUnitAndCoords ζ x' : Subalgebra k Ω), w f ≤ 1 := by
  refine IntegerSubalgebra.valuation_le_one_of_mem_adjoin hw ?_
  rintro z (rfl | rfl | ⟨i, rfl⟩)
  · exact hζ.le
  · rw [map_inv₀, hζ, inv_one]
  · exact (hx i).le

theorem unit_mem_adjoinUnitAndCoords {r : ℕ} (ζ : Ω) (x' : Fin r → Ω) : ζ ∈ (adjoinUnitAndCoords ζ x' : Subalgebra k Ω) :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem inv_unit_mem_adjoinUnitAndCoords {r : ℕ} (ζ : Ω) (x' : Fin r → Ω) : ζ⁻¹ ∈ (adjoinUnitAndCoords ζ x' : Subalgebra k Ω) :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem coord_mem_adjoinUnitAndCoords {r : ℕ} (ζ : Ω) (x' : Fin r → Ω) (i : Fin r) : x' i ∈ (adjoinUnitAndCoords ζ x' : Subalgebra k Ω) :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

theorem prod_mem_adjoinUnitAndCoords {r : ℕ} (ζ : Ω) (x' : Fin r → Ω) : (∏ i, x' i) ∈ (adjoinUnitAndCoords ζ x' : Subalgebra k Ω) :=
  prod_mem fun i _ => coord_mem_adjoinUnitAndCoords ζ x' i

theorem exists_laurentMonomial_mul_zpow_eq_prod_mul {r : ℕ} {ζ : Ω} {x' : Fin r → Ω} (hx0 : ∀ i, x' i ≠ 0) (α : Fin r → ℤ)
    (hα : ∀ j, 0 < α j) (β : ℤ) :
    ∃ z ∈ (adjoinUnitAndCoords ζ x' : Subalgebra k Ω), laurentMonomial x' α * ζ ^ β = (∏ i, x' i) * z := by
  refine ⟨laurentMonomial x' (α - 1) * ζ ^ β, mul_mem (laurentMonomial_mem (fun i => coord_mem_adjoinUnitAndCoords ζ x' i)
    (fun i => by have := hα i; simp only [Pi.sub_apply, Pi.one_apply]; omega))
    (zpow_mem_of_mem_of_inv_mem (unit_mem_adjoinUnitAndCoords ζ x') (inv_unit_mem_adjoinUnitAndCoords ζ x') β), ?_⟩
  have h1 : laurentMonomial x' α = laurentMonomial x' 1 * laurentMonomial x' (α - 1) := by
    rw [← laurentMonomial_add hx0]; congr 1; ring
  have h2 : laurentMonomial x' 1 = ∏ i, x' i := by simp [laurentMonomial]
  rw [h1, h2]; ring

end Desingularization.SemistableReduction.GoodCharts.UnitAndCoordinateAdjunction
