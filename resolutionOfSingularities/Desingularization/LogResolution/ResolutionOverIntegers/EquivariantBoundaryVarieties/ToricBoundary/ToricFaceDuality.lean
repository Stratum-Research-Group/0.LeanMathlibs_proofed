import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceConstraints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDualityOfFaceDuality
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FarkasDuality

open Classical

theorem exists_add_mem_closure_of_dual_nonneg {n m : ℕ} (g : Fin m → Fin n → ℤ) (F : Set (Fin n → ℤ))
    (hFQ : F ⊆ AddSubmonoid.closure (Set.range g)) (h0 : (0 : Fin n → ℤ) ∈ F)
    (hface : ∀ a ∈ AddSubmonoid.closure (Set.range g), ∀ b ∈ AddSubmonoid.closure (Set.range g),
      a + b ∈ F ↔ a ∈ F ∧ b ∈ F)
    (hsat : ∀ a, ∀ N : ℕ, 0 < N → N • a ∈ AddSubmonoid.closure (Set.range g) →
      a ∈ AddSubmonoid.closure (Set.range g))
    (w : Fin n → ℤ) (hw : ∀ lam : (Fin n → ℤ) →+ ℤ, (∀ q ∈ AddSubmonoid.closure (Set.range g), 0 ≤ lam q) →
      (∀ q ∈ F, lam q = 0) → (∀ q ∈ AddSubmonoid.closure (Set.range g), q ∉ F → 0 < lam q) → 0 ≤ lam w) :
    ∃ b ∈ AddSubmonoid.closure (Set.range g), ∃ f ∈ F, w + f = b := by
  have hpos : ∀ i, ∃ y : Fin n → ℤ, (∀ j, 0 ≤ dotProductHom y (faceConstraints g F j)) ∧ (g i ∉ F → 0 < dotProductHom y (g i)) := by
    intro i
    by_cases hi : g i ∈ F
    · exact ⟨0, fun j => by simp [dotProductHom_apply], fun h => absurd hi h⟩
    rcases farkas_alternative (faceConstraints g F) (-g i) with ⟨y, hy, hyv⟩ | ⟨D, hD, z, hz⟩
    · exact ⟨y, hy, fun _ => by rw [map_neg] at hyv; linarith⟩
    · obtain ⟨f, hf, hQ⟩ := exists_add_mem_closure_of_nsmul_eq_sum g F hFQ h0 hface hsat _ D hD z hz
      exact absurd ((hface _ (mem_closure_range g i) _ hQ).1 (by rwa [add_neg_cancel_left])).1 hi
  choose Y hY0 hY using hpos
  have hy0c : ∀ j, 0 ≤ dotProductHom (∑ i, Y i) (faceConstraints g F j) := fun j => by
    rw [dotProductHom_sum_left]; exact Finset.sum_nonneg fun i _ => hY0 i j
  obtain ⟨hy0g, hy0Q, hy0F⟩ := nonneg_of_nonneg_faceConstraints g F hFQ hface _ hy0c
  have hy0pos : ∀ q ∈ AddSubmonoid.closure (Set.range g), q ∉ F → 0 < dotProductHom (∑ i, Y i) q := by
    intro q hq hqF
    obtain ⟨a, rfl⟩ := (mem_closure_range_iff g).1 hq
    obtain ⟨i, hai, hgi⟩ := exists_ne_zero_not_mem_of_sum_nsmul_not_mem g F hFQ h0 hface a hqF
    rw [dotProductHom_sum_nsmul]
    have h1 : 0 < dotProductHom (∑ i, Y i) (g i) := by
      rw [dotProductHom_sum_left]
      exact lt_of_lt_of_le (hY i hgi) (Finset.single_le_sum (f := fun j => dotProductHom (Y j) (g i))
        (fun j _ => (nonneg_of_nonneg_faceConstraints g F hFQ hface (Y j) (hY0 j)).1 i) (Finset.mem_univ i))
    have h2 : (0:ℤ) < (a i : ℤ) * dotProductHom (∑ i, Y i) (g i) :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hai) h1
    exact lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun j => (a j : ℤ) * dotProductHom (∑ i, Y i) (g j))
      (fun j _ => mul_nonneg (by positivity) (hy0g j)) (Finset.mem_univ i))
  rcases farkas_alternative (faceConstraints g F) w with ⟨y, hy, hyw⟩ | ⟨D, hD, z, hz⟩
  · exfalso
    obtain ⟨-, hyQ, hyF⟩ := nonneg_of_nonneg_faceConstraints g F hFQ hface y hy
    obtain ⟨N, hN⟩ := exists_nat_gt (dotProductHom (∑ i, Y i) w)
    have h := hw (dotProductHom (N • y + ∑ i, Y i))
      (fun q hq => by
        rw [dotProductHom_add_left, dotProductHom_nsmul_left]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hyQ q hq)) (hy0Q q hq))
      (fun q hq => by rw [dotProductHom_add_left, dotProductHom_nsmul_left, hyF q hq, hy0F q hq]; ring)
      (fun q hq hqF => by
        rw [dotProductHom_add_left, dotProductHom_nsmul_left]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (hyQ q hq)) (hy0pos q hq hqF))
    rw [dotProductHom_add_left, dotProductHom_nsmul_left] at h
    have h3 : (N : ℤ) * dotProductHom y w ≤ (N : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg N)
    linarith
  · obtain ⟨f, hf, hQ⟩ := exists_add_mem_closure_of_nsmul_eq_sum g F hFQ h0 hface hsat w D hD z hz
    exact ⟨w + f, hQ, f, hf, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FarkasDuality

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

theorem toricFaceDuality : LaurentLocalization.ToricFaceDuality := by
  intro n Q F hT hFQ h0 hface w hw
  obtain ⟨hfg, hsat, -⟩ := hT
  obtain ⟨S, hS, -⟩ := hfg.exists_minimal_closure_eq
  let g : Fin S.card → Fin n → ℤ := fun i => (S.equivFin.symm i : Fin n → ℤ)
  have hg : Set.range g = (S : Set (Fin n → ℤ)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2
    · intro hx; exact ⟨S.equivFin ⟨x, hx⟩, by simp [g]⟩
  have hQ : Q = AddSubmonoid.closure (Set.range g) := by rw [hg, hS]
  subst hQ
  exact FarkasDuality.exists_add_mem_closure_of_dual_nonneg g F hFQ h0 hface (fun a N hN h => hsat a N hN h) w hw

theorem sharpToricDuality : EtaleToricBoundary.SharpToricDuality := EtaleToricBoundary.sharpToricDuality_of_toricFaceDuality toricFaceDuality

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
