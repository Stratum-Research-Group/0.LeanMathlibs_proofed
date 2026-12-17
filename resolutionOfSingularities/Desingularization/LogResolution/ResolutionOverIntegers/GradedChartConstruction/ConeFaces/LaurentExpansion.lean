import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ToricNormalityDefs
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
universe u

namespace LaurentExpansion
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem laurentMonomial_add {l : ℕ} {v : Fin l → K'} (hv0 : ∀ j, v j ≠ 0) (b b' : Fin l → ℤ) :
    laurentMonomial v (b + b') = laurentMonomial v b * laurentMonomial v b' := by
  unfold laurentMonomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add₀ (hv0 j)]

theorem laurentMonomial_single {l : ℕ} (v : Fin l → K') (i : Fin l) (n : ℤ) : laurentMonomial v (Pi.single i n) = v i ^ n := by
  unfold laurentMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

theorem sum_laurentMonomial_eq_sum_image {l : ℕ} {ι : Type*} (S : Finset ι) (c : ι → K) (β : ι → Fin l → ℤ) (T : Fin l → K') :
    ∑ i ∈ S, algebraMap K K' (c i) * laurentMonomial T (β i) =
      ∑ b ∈ S.image β, algebraMap K K' (∑ i ∈ S with β i = b, c i) * laurentMonomial T b := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := β) (t := S.image β) (fun i hi => Finset.mem_image_of_mem β hi)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

def HasBoundedLaurentExpansion (A : Subalgebra k K) (g : K) {l : ℕ} (T : Fin l → K') (x : K') : Prop :=
  ∃ (D : Finset (Fin l → ℤ)) (c : (Fin l → ℤ) → K) (N : ℕ), (∀ b, g ^ N * c b ∈ A) ∧
    x = ∑ b ∈ D, algebraMap K K' (c b) * laurentMonomial T b

theorem hasBoundedLaurentExpansion_sum (A : Subalgebra k K) (g : K) {l : ℕ} (T : Fin l → K') {ι : Type*} (S : Finset ι)
    (c : ι → K) (β : ι → Fin l → ℤ) (N : ℕ) (hc : ∀ i, g ^ N * c i ∈ A) :
    HasBoundedLaurentExpansion A g T (∑ i ∈ S, algebraMap K K' (c i) * laurentMonomial T (β i)) :=
  ⟨S.image β, fun b => ∑ i ∈ S with β i = b, c i, N,
    fun b => by rw [Finset.mul_sum]; exact Subalgebra.sum_mem _ fun i _ => hc i, sum_laurentMonomial_eq_sum_image S c β T⟩

theorem hasBoundedLaurentExpansion_single (A : Subalgebra k K) (g : K) {l : ℕ} (T : Fin l → K') (a : K) (b : Fin l → ℤ) (N : ℕ)
    (ha : g ^ N * a ∈ A) : HasBoundedLaurentExpansion A g T (algebraMap K K' a * laurentMonomial T b) := by
  classical
  refine ⟨{b}, fun b' => if b' = b then a else 0, N, fun b' => ?_, ?_⟩
  · show g ^ N * (if b' = b then a else 0) ∈ A
    split_ifs
    · exact ha
    · rw [mul_zero]; exact Subalgebra.zero_mem _
  · simp

theorem pow_mul_mem_of_le (A : Subalgebra k K) (g : K) (hg : g ∈ A) {c : K} {N M : ℕ} (h : N ≤ M)
    (hc : g ^ N * c ∈ A) : g ^ M * c ∈ A := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm (g ^ N), mul_assoc]
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hg d) hc

theorem laurentMonomial_zero {l : ℕ} (T : Fin l → K') : laurentMonomial T 0 = 1 := by unfold laurentMonomial; simp

def laurentExpansionSubalgebra (A : Subalgebra k K) (g : K) (hg : g ∈ A) {l : ℕ} (T : Fin l → K') (hT : ∀ j, T j ≠ 0) :
    Subalgebra k K' where
  carrier := {x | HasBoundedLaurentExpansion A g T x}
  mul_mem' := by
    rintro x y ⟨D1, c1, N1, h1, rfl⟩ ⟨D2, c2, N2, h2, rfl⟩
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have e : ∀ p ∈ D1 ×ˢ D2, algebraMap K K' (c1 p.1) * laurentMonomial T p.1 * (algebraMap K K' (c2 p.2) * laurentMonomial T p.2) =
        algebraMap K K' (c1 p.1 * c2 p.2) * laurentMonomial T (p.1 + p.2) := fun p _ => by
      rw [map_mul, laurentMonomial_add hT]; ring
    rw [Finset.sum_congr rfl e]
    refine hasBoundedLaurentExpansion_sum A g T _ (fun p : (Fin l → ℤ) × (Fin l → ℤ) => c1 p.1 * c2 p.2)
      (fun p : (Fin l → ℤ) × (Fin l → ℤ) => p.1 + p.2) (N1 + N2) fun p => ?_
    show g ^ (N1 + N2) * (c1 p.1 * c2 p.2) ∈ A
    rw [pow_add, mul_mul_mul_comm]
    exact Subalgebra.mul_mem _ (h1 _) (h2 _)
  one_mem' := ⟨{0}, fun _ => 1, 0, fun _ => by rw [pow_zero, one_mul]; exact Subalgebra.one_mem _, by
    simp [laurentMonomial_zero]⟩
  add_mem' := by
    rintro x y ⟨D1, c1, N1, h1, rfl⟩ ⟨D2, c2, N2, h2, rfl⟩
    have e := Finset.sum_disjSum D1 D2 (fun i => algebraMap K K' (Sum.elim c1 c2 i) * laurentMonomial T (Sum.elim id id i))
    simp only [Sum.elim_inl, Sum.elim_inr, id] at e
    rw [← e]
    refine hasBoundedLaurentExpansion_sum A g T _ _ _ (max N1 N2) fun i => ?_
    rcases i with b | b
    · exact pow_mul_mem_of_le A g hg (le_max_left _ _) (h1 b)
    · exact pow_mul_mem_of_le A g hg (le_max_right _ _) (h2 b)
  zero_mem' := ⟨∅, fun _ => 0, 0, fun _ => by rw [mul_zero]; exact Subalgebra.zero_mem _, by simp⟩
  algebraMap_mem' := fun r => by
    have := hasBoundedLaurentExpansion_single A g T (algebraMap k K r) 0 0 (by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r)
    rwa [laurentMonomial_zero, mul_one, ← IsScalarTower.algebraMap_apply] at this

end LaurentExpansion

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.LaurentExpansion in
theorem exists_laurentExpansion_of_mem_adjoin_inv (k : Type u) [CommRing k] (K K' : Type u) [Field K] [Algebra k K] [Field K']
    [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] (A : Subalgebra k K) (g : K) (hg : g ∈ A) {l : ℕ}
    (t : Fin l → K'ˣ) :
    ∀ x ∈ Algebra.adjoin k ((mapToExtensionField (K' := K') A : Set K') ∪ {(algebraMap K K' g)⁻¹} ∪
      Set.range (fun i => (t i : K')) ∪ Set.range (fun i => ((t i)⁻¹ : K'ˣ) : Fin l → K')),
    ∃ (D : Finset (Fin l → ℤ)) (c : (Fin l → ℤ) → K), (∀ b, ∃ N : ℕ, g ^ N * c b ∈ A) ∧
      x = ∑ b ∈ D, algebraMap K K' (c b) * laurentMonomial (fun i => (t i : K')) b := by
  intro x hx
  have hT : ∀ j, (fun i => (t i : K')) j ≠ 0 := fun j => (t j).ne_zero
  have hsub : (mapToExtensionField (K' := K') A : Set K') ∪ {(algebraMap K K' g)⁻¹} ∪
      Set.range (fun i => (t i : K')) ∪ Set.range (fun i => ((t i)⁻¹ : K'ˣ) : Fin l → K') ⊆
      (laurentExpansionSubalgebra A g hg (fun i => (t i : K')) hT : Set K') := ?_
  · obtain ⟨D, c, N, hc, e⟩ := Algebra.adjoin_le hsub hx
    exact ⟨D, c, fun b => ⟨N, hc b⟩, e⟩
  rintro y (((hy | hy) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hy
    have := hasBoundedLaurentExpansion_single A g (fun i => (t i : K')) a 0 0 (by rwa [pow_zero, one_mul])
    rwa [laurentMonomial_zero, mul_one] at this
  · rw [Set.mem_singleton_iff.1 hy, ← map_inv₀]
    have := hasBoundedLaurentExpansion_single A g (fun i => (t i : K')) g⁻¹ 0 1 (by
      by_cases h0 : g = 0
      · rw [h0, inv_zero, mul_zero]; exact Subalgebra.zero_mem _
      · rw [pow_one, mul_inv_cancel₀ h0]; exact Subalgebra.one_mem _)
    rwa [laurentMonomial_zero, mul_one] at this
  · have := hasBoundedLaurentExpansion_single A g (fun i => (t i : K')) 1 (Pi.single i 1) 0 (by
      rw [pow_zero, one_mul]; exact Subalgebra.one_mem _)
    rwa [map_one, one_mul, laurentMonomial_single, zpow_one] at this
  · have := hasBoundedLaurentExpansion_single A g (fun i => (t i : K')) 1 (Pi.single i (-1)) 0 (by
      rw [pow_zero, one_mul]; exact Subalgebra.one_mem _)
    rwa [map_one, one_mul, laurentMonomial_single, zpow_neg_one, ← Units.val_inv_eq_inv_val] at this

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
