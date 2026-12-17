import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DeckGroupClosure
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_det_sub_one_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (h : ∀ a b, ‖M a b - if a = b then 1 else 0‖ < 1) : ‖M.det‖ = 1 := by
  have hle : ∀ a b, ‖M a b‖ ≤ 1 := fun a b => by
    have e : M a b = (M a b - if a = b then 1 else 0) + (if a = b then 1 else 0) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a b).le ?_)
    split_ifs <;> simp
  set M' : Matrix (Fin n) (Fin n) (stalk F) := fun a b => ⟨M a b, mem_integers.2 (hle a b)⟩ with hM'
  have hmap : (stalk F).subtype.mapMatrix M' = M := by ext a b; rfl
  have hdet : ((M'.det : stalk F) : F) = M.det := by
    rw [← hmap, ← RingHom.map_det]; rfl
  have hres : (IsLocalRing.residue (stalk F)).mapMatrix M' = 1 := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue (stalk F)),
      ← map_zero (IsLocalRing.residue (stalk F))]
    split_ifs with hab
    · rw [← map_sub]
      by_contra hne
      have h3 := (residue_ne_zero_iff (M' a b - 1)).1 hne
      have h4 : ‖M a b - 1‖ = 1 := by simpa [hM'] using h3
      have h2 := h a b
      rw [if_pos hab] at h2
      linarith
    · rw [map_zero, sub_zero]
      by_contra hne
      have h3 := (residue_ne_zero_iff (M' a b)).1 hne
      have h4 : ‖M a b‖ = 1 := h3
      have h2 := h a b
      rw [if_neg hab, sub_zero] at h2
      linarith
  have h1 : IsLocalRing.residue (stalk F) M'.det ≠ 0 := by
    rw [RingHom.map_det, hres, Matrix.det_one]; exact one_ne_zero
  rw [← hdet]; exact (residue_ne_zero_iff _).1 h1

end

section
variable {j : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma isAutomorphism_of_norm_sub_lt {δ : Fin j → series j F} (hδ : unitIntervalSet δ) {ρ : ℝ} (hρ1 : ρ < 1)
    (hdisp : ∀ m, supNorm (δ m - X m) ≤ ρ) : IsAutomorphism δ := by
  refine ⟨hδ, ?_⟩
  have e : constantCoeff (jacobian δ) =
      (Matrix.of fun a b => coeff (Finsupp.single b 1) (δ a)).det := by
    rw [jacobian, RingHom.map_det]
    congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact (coeff_single_eq b (δ a)).symm
  rw [e]
  refine norm_det_sub_one_lt _ fun a b => ?_
  simp only [Matrix.of_apply]
  have hX : (if a = b then (1 : F) else 0) = coeff (Finsupp.single b 1) (X a : series j F) := by
    rw [coeff_X]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab, if_neg]; intro h; exact hab (Finsupp.single_left_injective one_ne_zero h).symm
  rw [hX, ← map_sub]
  exact ((norm_coeff_le_supNorm (hasBoundedCoeffs_sub (hδ.isBounded a) (hasBoundedCoeffs_X a)) _).trans (hdisp a)).trans_lt hρ1

lemma isAutomorphism_of_map_X : IsAutomorphism (fun m => (X m : series j F)) :=
  ⟨unitIntegral_X, by rw [jacobian_X, map_one, norm_one]⟩

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
