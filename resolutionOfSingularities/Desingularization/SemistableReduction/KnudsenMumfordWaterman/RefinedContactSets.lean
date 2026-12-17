import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeCoordinates
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.TightFaces
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.TightPerturbation

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem exists_pos_abs_mul_le {α : Type*} (F : Finset α) (η : α → ℚ) {δ : ℚ} (hδ : 0 < δ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ ε', 0 ≤ ε' → ε' ≤ ε → ∀ a ∈ F, |ε' * η a| ≤ δ := by
  have hS : 0 ≤ ∑ a ∈ F, |η a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hden : 0 < ∑ a ∈ F, |η a| + 1 := by linarith
  refine ⟨δ / (∑ a ∈ F, |η a| + 1), div_pos hδ hden, fun ε' h0 h1 a ha => ?_⟩
  have hle : |η a| ≤ ∑ a ∈ F, |η a| + 1 := by
    have := Finset.single_le_sum (f := fun a => |η a|) (fun a _ => abs_nonneg _) ha
    linarith
  rw [abs_mul, abs_of_nonneg h0]
  calc ε' * |η a| ≤ δ / (∑ a ∈ F, |η a| + 1) * (∑ a ∈ F, |η a| + 1) :=
        mul_le_mul h1 hle (abs_nonneg _) (div_pos hδ hden).le
    _ = δ := div_mul_cancel₀ _ hden.ne'

theorem isTight_congr {r : ℕ} {B S : Finset (RatVec r)} {g g' : RatVec r → ℚ}
    (h : ∀ a ∈ B, g a = g' a) : IsTight B g S ↔ IsTight B g' S := by
  constructor
  · rintro ⟨hSB, m, hm, hmS⟩
    exact ⟨hSB, m, fun a ha => (h a ha) ▸ hm a ha, fun a ha => (hmS a ha).trans (h a (hSB ha))⟩
  · rintro ⟨hSB, m, hm, hmS⟩
    exact ⟨hSB, m, fun a ha => (h a ha).symm ▸ hm a ha,
      fun a ha => (hmS a ha).trans (h a (hSB ha)).symm⟩

theorem isTight_of_isTight_mul_pos {r : ℕ} {B S : Finset (RatVec r)} {g : RatVec r → ℚ} {t : ℚ} (ht : 0 < t)
    (h : IsTight B (fun a => t * g a) S) : IsTight B g S := by
  obtain ⟨hSB, m, hm, hmS⟩ := h
  refine ⟨hSB, t⁻¹ • m, fun a ha => ?_, fun a ha => ?_⟩
  · have h1 : t * g a ≤ m a := hm a ha
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [show t⁻¹ * m a = m a / t by ring, le_div_iff₀ ht]
    linarith
  · have h1 : m a = t * g a := hmS a ha
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [h1, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

theorem finiteCone_insert_zero {r : ℕ} (S : Finset (RatVec r)) : finiteCone (insert 0 S) = finiteCone S := by
  by_cases h : (0 : RatVec r) ∈ S
  · rw [Finset.insert_eq_of_mem h]
  · apply Set.Subset.antisymm
    · rintro x ⟨a, ha, rfl⟩
      exact ⟨a, ha, by rw [Finset.sum_insert h, smul_zero, zero_add]⟩
    · exact finiteCone_subset_finiteCone_of_subset (Finset.subset_insert _ _)

theorem subset_of_isFullContactSet {r : ℕ} {B : Finset (RatVec r)} {g : RatVec r → ℚ} {C : Finset (RatVec r)}
    (h : IsFullContactSet B g C) : C ⊆ B := h.isTight.1

variable {n : ℕ} {r : Fin n → ℕ}

theorem subset_of_isChart {D : SubdivisionStepData n r} {i : Fin n} {ρ R : Finset (RatVec (r i))} (h : D.IsChart i ρ R) :
    R ⊆ ρ := by
  rcases h.2 with ⟨-, rfl⟩ | ⟨-, b, -, -, rfl⟩
  · exact le_refl _
  · exact Finset.erase_subset _ _

theorem exists_isContactSet_refinedPoints_filter_mem_cone (hCo : SimplexCoordsAreCoords) {D : SubdivisionStepData n r} (hD : D.IsAdmissible) (i : Fin n) {ρ : Finset (RatVec (r i))}
    (hρ : IsFullContactSet (D.s.A i) (D.s.w i) ρ) :
    ∃ m, IsContactSet (D.A' i) (D.weightOfCoords i) m ((D.A' i).filter fun p => p ∈ finiteCone ρ) := by
  obtain ⟨⟨m, hmC⟩, -⟩ := hρ
  have key : ∀ p ∈ D.A' i, D.weightOfCoords i p ≤ m p ∧ (D.weightOfCoords i p = m p ↔ p ∈ finiteCone ρ) := fun p hp =>
    coordinateSumLeContactForm _ _ _ _ p _ m (hD.simp i) (hCo n r D hD i p ((hD.pts i p).mp hp).1) hmC
  refine ⟨m, fun p hp => (key p hp).1, fun p => ?_⟩
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hpc⟩
    exact ⟨hp, ((key p hp).2.mpr hpc).symm⟩
  · rintro ⟨hp, heq⟩
    exact ⟨hp, (key p hp).2.mp heq.symm⟩

theorem exists_isFullContactSet_of_mem_finiteCone_refinedPoints (h22 : ExistsFullContactSetMemCone) (hRefinedStateOfCompatWeights : RefinedStateOfCompatibleWeights) (hRefinedPointsGenerateSimplexCone : RefinedPointsGenerateSimplexCone) {D : SubdivisionStepData n r} (hD : D.IsAdmissible) (i : Fin n) :
    ∀ p ∈ finiteCone (D.A' i), ∃ ρ, IsFullContactSet (D.s.A i) (D.s.w i) ρ ∧
      p ∈ finiteCone ((D.A' i).filter fun p => p ∈ finiteCone ρ) := by
  intro p hp
  have hst := hRefinedStateOfCompatWeights n r D hD (fun _ _ => 0) (fun _ _ _ _ _ => rfl)
  have h1 : finiteCone (D.A' i) = D.X.cellCone i := hst.gen i
  have h2 : finiteCone (D.s.A i) = D.X.cellCone i := hD.st.gen i
  rw [h1, ← h2] at hp
  have hpt : IsPointed (D.s.A i) := ⟨D.X.l i, fun a ha => by
    rw [(hD.st.mem i a ha).2.2]
    exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hD.st.cpos)⟩
  obtain ⟨C, hC, hpC⟩ := h22 _ _ (D.s.w i) p hpt hp
  refine ⟨C, hC, ?_⟩
  rw [hRefinedPointsGenerateSimplexCone n r D hD i C hC.isTight]
  exact hpC

end Desingularization.SemistableReduction.RationalConeComplexes
