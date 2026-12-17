import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.TorusIntegralModel
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.WoundTorus

variable {p : ℕ} [hp : Fact p.Prime]

theorem isWound_of_reduction (hIsSeparablyWound : IsSeparablyWound.{u} p) {E S : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]
    [NormedField S] [IsUltrametricDist S] (T : E →+* S) {j e m : ℕ} (u : Fin j → E) (b : Fin e → S)
    (M : Matrix (Fin m) (Fin m) E) (I : Set (MvPolynomial (Fin m) E)) (hT : ∀ x, ‖T x‖ = ‖x‖)
    (hu : IsOrthogonalBasis p u) (hub : IsOrthogonalBasis p (Sum.elim (fun a => T (u a)) b)) (hMd : ∀ a, M a a ≠ 0)
    (hMt : ∀ a l, a < l → M a l = 0) (hI : BoundedDegree I) :
    IsWound (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M I) ↔ IsWound (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction (M.map T) (MvPolynomial.map T '' I)) := by
  have hM : IsLowerTriangular M := hMt
  obtain ⟨d, G, β, hGV, hGle, hGp, hGsp⟩ := exists_reduced_basis _ _ (finiteDimensional_space M hM hMd I hI) le_rfl
  choose Gt hGt using fun s => lift_integers (G s) (hGle s)
  have hGV' : ∀ s, substitution M (G s) ∈ Submodule.span E I := fun s => hGV s
  have hGsp' : ∀ Q, substitution M Q ∈ Submodule.span E I → Q = ∑ s, coeff (β s) Q • G s :=
    fun Q hQ => hGsp Q hQ
  set G' : Fin d → MvPolynomial (Fin m) S := fun s => map T (G s) with hG'
  have hGle' : ∀ s α, ‖coeff α (G' s)‖ ≤ 1 := fun s α => by
    rw [hG']; dsimp only; rw [coeff_map, hT]; exact hGle s α
  choose Gt' hGt' using fun s => lift_integers (G' s) (hGle' s)
  have hGV'' : ∀ s, substitution (M.map T) (G' s) ∈ Submodule.span S (map T '' I) := fun s => by
    rw [hG']; dsimp only; rw [← map_substitution]; exact map_mem_span T (hGV' s)
  have hGp' : ∀ s s', coeff (β s') (G' s) = if s = s' then 1 else 0 := fun s s' => by
    rw [hG']; dsimp only; rw [coeff_map, hGp]; split_ifs <;> simp
  have huM : IsUnit M.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_lowerTriangular hM hMd)
  have hGsp'' : ∀ Q, substitution (M.map T) Q ∈ Submodule.span S (map T '' I) →
      Q = ∑ s, coeff (β s) Q • G' s := by
    intro Q hQ
    have h1 := substitution_inv_mem T I M huM G β hGsp' _ hQ
    rw [substitution_comp, map_inv_right T M huM, substitution_one] at h1
    exact expand_at_pivot G' β hGp' Q h1
  set φ := torusMap T hT with hφ
  have hA := extension_reduction_eq φ M I G Gt β hGt hGV' hGsp'
  have hB := extension_reduction_eq (RingHom.id (residue S)) (M.map T) (map T '' I) G' Gt' β hGt' hGV'' hGsp''
  have hC : ∀ s, map (IsLocalRing.residue (extensionIntegers S)) (Gt' s) =
      map φ (map (IsLocalRing.residue (extensionIntegers E)) (Gt s)) := by
    intro s; ext α
    rw [coeff_map, coeff_map, coeff_map, hφ, residue_comparisonMap]
    congr 1
    apply Subtype.ext
    rw [coe_apply]
    have h1 := congrArg (coeff α) (hGt' s)
    have h2 := congrArg (coeff α) (hGt s)
    rw [coeff_map] at h1 h2
    rw [hG'] at h1; dsimp only at h1; rw [coeff_map, ← h2] at h1
    exact h1
  have hspan : Submodule.span (residue S) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction (M.map T) (map T '' I)) =
      Submodule.span (residue S) (map φ '' Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M I) := by
    rw [← extension_id_eq, hB]
    change _ = extension φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M I)
    rw [hA]
    simp only [MvPolynomial.map_id, hC]
  have hW1 := isWound_congr hspan
  haveI := charP_residueField (E := E) p
  haveI hSp : CharP S p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast T, CharP.cast_eq_zero, map_zero]
  have hBdd := bddAbove_reduction M I G Gt β hGt hGsp'
  have hPB1 := isBounded_residue p hu
  have hPB2 := isBounded_residue p hub
  have heq : (Sum.elim (fun s => φ (IsLocalRing.residue (extensionIntegers E) (ringUnit p hu s)))
      (fun i => IsLocalRing.residue (extensionIntegers S) (ringUnit p hub (Sum.inr i)))) =
      fun i => IsLocalRing.residue (extensionIntegers S) (ringUnit p hub i) := by
    funext i; rcases i with s | i
    · show φ (IsLocalRing.residue (extensionIntegers E) (ringUnit p hu s)) = IsLocalRing.residue (extensionIntegers S) (ringUnit p hub (Sum.inl s))
      rw [hφ, residue_comparisonMap]
      rfl
    · rfl
  have hWS1 := (hIsSeparablyWound (residue E) (residue S) φ j e m (fun s => IsLocalRing.residue (extensionIntegers E) (ringUnit p hu s))
    (fun i => IsLocalRing.residue (extensionIntegers S) (ringUnit p hub (Sum.inr i))) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M I) hPB1
    (by rw [heq]; exact hPB2) hBdd).1
  exact hWS1.trans hW1.symm

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.WoundTorus
