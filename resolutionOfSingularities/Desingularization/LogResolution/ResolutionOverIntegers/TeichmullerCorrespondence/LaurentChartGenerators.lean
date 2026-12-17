import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AwayFiniteGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DescendedNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh]

theorem mem_comapBase {R' : Subalgebra Λ Kh} {x : K} : x ∈ comapBase (K := K) R' ↔ algebraMap K Kh x ∈ R' := Iff.rfl

theorem isLocalSubalgebra_comapBase {R' : Subalgebra Λ Kh} (hR' : IsLocalSubalgebra R') : IsLocalSubalgebra (comapBase (K := K) R') := by
  intro x hx
  have toU : ∀ y : K, IsUnitIn R' (algebraMap K Kh y) → IsUnitIn (comapBase (K := K) R') y := by
    intro y ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by rw [h, map_zero]), ?_⟩
    rw [mem_comapBase, map_inv₀]
    exact h3
  rcases hR' _ hx with h | h
  · exact Or.inl (toU x h)
  · refine Or.inr (toU _ ?_)
    rwa [map_sub, map_one]

theorem adjoinCoords_fg {A : Subalgebra Λ K} (hA : A.FG) {n : ℕ} (z : Fin n → Kh) : (adjoinCoords A z).FG :=
  fg_adjoin_union (hA.map _) (Set.finite_range z)

noncomputable def unitCoordsProd {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → Kh) : Kh := ∏ i : Fin e₁, z (Fin.castAdd e₂ i)

def laurentChartGenerators (A : Subalgebra Λ K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → Kh) : Set Kh :=
  (mapToExtensionField (K' := Kh) A : Set Kh) ∪ Set.range z ∪ {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹}

theorem unitCoordsProd_mem_adjoinCoords (A : Subalgebra Λ K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → Kh) : unitCoordsProd z ∈ adjoinCoords A z :=
  Subalgebra.prod_mem _ fun i _ => coord_mem_adjoinCoords A z _

theorem unitCoordsProd_mul_inv_mem_adjoinCoords (A : Subalgebra Λ K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → Kh) (hz0 : ∀ i, z i ≠ 0) (i : Fin e₁) :
    unitCoordsProd z * (z (Fin.castAdd e₂ i))⁻¹ ∈ adjoinCoords A z := by
  unfold unitCoordsProd
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm, ← mul_assoc, inv_mul_cancel₀ (hz0 _), one_mul]
  exact Subalgebra.prod_mem _ fun j _ => coord_mem_adjoinCoords A z _

theorem exists_unitCoordsProd_pow_mul_mem_adjoinCoords (A : Subalgebra Λ K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → Kh) (hz0 : ∀ i, z i ≠ 0) {x : Kh}
    (hx : x ∈ Algebra.adjoin Λ (laurentChartGenerators A z)) : ∃ N : ℕ, unitCoordsProd z ^ N * x ∈ adjoinCoords A z := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (hx | hx) | ⟨i, rfl⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inl hx)⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inr hx)⟩
    · exact ⟨1, by rw [pow_one]; exact unitCoordsProd_mul_inv_mem_adjoinCoords A z hz0 i⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨N1, h1⟩ := hx
    obtain ⟨N2, h2⟩ := hy
    refine ⟨N1 + N2, ?_⟩
    have e : unitCoordsProd z ^ (N1 + N2) * (x + y) =
        unitCoordsProd z ^ N2 * (unitCoordsProd z ^ N1 * x) + unitCoordsProd z ^ N1 * (unitCoordsProd z ^ N2 * y) := by ring
    rw [e]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (unitCoordsProd_mem_adjoinCoords A z) _) h1)
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (unitCoordsProd_mem_adjoinCoords A z) _) h2)
  | mul x y _ _ hx hy =>
    obtain ⟨N1, h1⟩ := hx
    obtain ⟨N2, h2⟩ := hy
    refine ⟨N1 + N2, ?_⟩
    have e : unitCoordsProd z ^ (N1 + N2) * (x * y) = (unitCoordsProd z ^ N1 * x) * (unitCoordsProd z ^ N2 * y) := by ring
    rw [e]
    exact Subalgebra.mul_mem _ h1 h2

theorem adjoin_laurentChartGenerators_inv_eq_away (A : Subalgebra Λ K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → Kh) (hz0 : ∀ i, z i ≠ 0) {h : Kh}
    (h0 : h ≠ 0) (N : ℕ) (hN : unitCoordsProd z ^ N * h ∈ adjoinCoords A z) :
    Algebra.adjoin Λ (laurentChartGenerators A z ∪ {h⁻¹}) = away (adjoinCoords A z) (unitCoordsProd z ^ N * h * unitCoordsProd z) := by
  have hzm0 : unitCoordsProd z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hz0 _
  have hLpB : adjoinCoords A z ≤ Algebra.adjoin Λ (laurentChartGenerators A z ∪ {h⁻¹}) :=
    Algebra.adjoin_mono (fun x hx => Or.inl (Or.inl hx))
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ((hx | ⟨i, rfl⟩) | rfl)
    · exact le_away _ _ (Algebra.subset_adjoin hx)
    · have e : (z (Fin.castAdd e₂ i))⁻¹ =
          (unitCoordsProd z * (z (Fin.castAdd e₂ i))⁻¹) * (unitCoordsProd z ^ N * h) * (unitCoordsProd z ^ N * h * unitCoordsProd z)⁻¹ := by
        field_simp
      rw [e]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (le_away _ _ (unitCoordsProd_mul_inv_mem_adjoinCoords A z hz0 i)) (le_away _ _ hN))
        (inv_self_mem_away _ _)
    · have e : h⁻¹ = unitCoordsProd z ^ (N + 1) * (unitCoordsProd z ^ N * h * unitCoordsProd z)⁻¹ := by
        field_simp
        ring
      rw [e]
      exact Subalgebra.mul_mem _ (le_away _ _ (Subalgebra.pow_mem _ (unitCoordsProd_mem_adjoinCoords A z) _)) (inv_self_mem_away _ _)
  · apply Algebra.adjoin_le
    rintro x (hx | rfl)
    · exact hLpB hx
    · have hzi : (unitCoordsProd z)⁻¹ ∈ Algebra.adjoin Λ (laurentChartGenerators A z ∪ {h⁻¹}) := by
        unfold unitCoordsProd
        rw [← Finset.prod_inv_distrib]
        exact Subalgebra.prod_mem _ fun i _ => Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      have e : (unitCoordsProd z ^ N * h * unitCoordsProd z)⁻¹ = h⁻¹ * ((unitCoordsProd z)⁻¹) ^ (N + 1) := by
        rw [inv_pow, ← mul_inv, pow_succ]
        congr 1
        ring
      rw [e]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inr rfl)) (Subalgebra.pow_mem _ hzi _)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
