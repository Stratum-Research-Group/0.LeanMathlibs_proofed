import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductOverZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.SurjectiveWithBoundaryPullback
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.CommonHomogeneousPrincipalOpens
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseOfSpecSubset
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {Λ K L : Type u} [CommRing Λ] [Field K] [Field L] [Algebra Λ K] [Algebra Λ L]

theorem inv_mem_adjoinInverse_of_mul_eq {B : Subalgebra Λ L} {x y u : L} (hy : y ∈ B) (hu : x * y = u) (hu0 : u ≠ 0) :
    x⁻¹ ∈ adjoinInverse B u := by
  have hy0 : y ≠ 0 := fun h0 => hu0 (by rw [← hu, h0, mul_zero])
  have key : x⁻¹ = y * u⁻¹ := by
    rw [← hu, mul_inv, ← mul_assoc, mul_comm y, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
  rw [key]
  exact mul_mem (Algebra.subset_adjoin (Or.inl hy)) (Algebra.subset_adjoin (Or.inr rfl))

theorem map_mem_of_mem_adjoinInverse (ι : K →ₐ[Λ] L) {A : Subalgebra Λ K} {h : K} {C : Subalgebra Λ L}
    (hA : ∀ x ∈ A, ι x ∈ C) (hh : (ι h)⁻¹ ∈ C) : ∀ x ∈ adjoinInverse A h, ι x ∈ C := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hA x hx
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rwa [map_inv₀]
  | algebraMap r => rw [AlgHom.commutes]; exact C.algebraMap_mem r
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b

end

section
variable {Λ K K' L : Type u} [CommRing Λ] [Field K] [Field K'] [Field L] [Algebra Λ K] [Algebra Λ K'] [Algebra Λ L]
  [Algebra K K'] [IsScalarTower Λ K K']

theorem map_mem_of_mem_awayMixedLaurentExtension (m : K' →ₐ[Λ] L) (ι : K →ₐ[Λ] L) (hm : ∀ x, m (algebraMap K K' x) = ι x)
    {A : Subalgebra Λ K} {h : K} {e₁ e₂ : ℕ} {z : Fin (e₁ + e₂) → K'} {C : Subalgebra Λ L}
    (hA : ∀ x ∈ A, ι x ∈ C) (hh : (ι h)⁻¹ ∈ C) (hz : ∀ i, m (z i) ∈ C)
    (hzi : ∀ i : Fin e₁, (m (z (Fin.castAdd e₂ i)))⁻¹ ∈ C) : ∀ x ∈ awayMixedLaurentExtension A h z, m x ∈ C := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (hx | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      change m (algebraMap K K' y) ∈ C
      rw [hm]
      exact map_mem_of_mem_adjoinInverse ι hA hh y hy
    · exact hz i
    · rw [map_inv₀]; exact hzi i
  | algebraMap r => rw [AlgHom.commutes]; exact C.algebraMap_mem r
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b

theorem algebraMap_mem_awayMixedLaurentExtension {A : Subalgebra Λ K} {h : K} {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') {x : K}
    (hx : x ∈ adjoinInverse A h) : algebraMap K K' x ∈ awayMixedLaurentExtension A h z :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩))

theorem coord_mem_awayMixedLaurentExtension (A : Subalgebra Λ K) (h : K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') (i) :
    z i ∈ awayMixedLaurentExtension A h z :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem inv_coord_mem_awayMixedLaurentExtension (A : Subalgebra Λ K) (h : K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') (i : Fin e₁) :
    (z (Fin.castAdd e₂ i))⁻¹ ∈ awayMixedLaurentExtension A h z :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem map_mem_of_mem_adjoin_torsorCoords {r : ℕ} (m : K' →ₐ[Λ] L) (ι : K →ₐ[Λ] L) (hm : ∀ x, m (algebraMap K K' x) = ι x)
    {B₁ : Subalgebra Λ K} {I : Finset (Fin r)} {lam X : Fin r → K'} {C : Subalgebra Λ L}
    (hB : ∀ x ∈ B₁, ι x ∈ C) (hl : ∀ i ∈ I, m (lam i) ∈ C ∧ (m (lam i))⁻¹ ∈ C)
    (hX : ∀ i ∉ I, m (X i) ∈ C ∧ (m (X i))⁻¹ ∈ C) :
    ∀ x ∈ Algebra.adjoin Λ (((mapToExtensionField (K' := K') B₁ : Subalgebra Λ K') : Set K') ∪
      {x | ∃ i ∈ I, x = lam i ∨ x = (lam i)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹}), m x ∈ C := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (hx | ⟨i, hi, rfl | rfl⟩) | ⟨i, hi, rfl | rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      change m (algebraMap K K' y) ∈ C
      rw [hm]
      exact hB y hy
    · exact (hl i hi).1
    · rw [map_inv₀]; exact (hl i hi).2
    · exact (hX i hi).1
    · rw [map_inv₀]; exact (hX i hi).2
  | algebraMap r => rw [AlgHom.commutes]; exact C.algebraMap_mem r
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra
