import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.WeightedGaussCompletion.ValuationSubringMap
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.WoundnessTransport

variable {p : ℕ} [hp : Fact p.Prime]

theorem isWound_initialReductions_map_iff (hWoundInvariance : WoundInvariance.{u} p) {E S : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]
    [NormedField S] [IsUltrametricDist S] (T : E →+* S) {j e m : ℕ} (u : Fin j → E) (b : Fin e → S)
    (M : Matrix (Fin m) (Fin m) E) (I : Set (MvPolynomial (Fin m) E)) (hT : ∀ x, ‖T x‖ = ‖x‖)
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hub : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => T (u a)) b)) (hMd : ∀ a, M a a ≠ 0)
    (hMt : ∀ a l, a < l → M a l = 0) (hI : BoundedTotalDegree I) :
    IsWound (initialReductions M I) ↔ IsWound (initialReductions (M.map T) (MvPolynomial.map T '' I)) := by
  have hM : IsLowerTriangular M := hMt
  obtain ⟨d, G, β, hGV, hGle, hGp, hGsp⟩ := hasPivotBasis_of_finrank_le _ _ (finiteDimensional_comap_linearSubst_span M hM hMd I hI) le_rfl
  choose Gt hGt using fun s => exists_map_subtype_eq_of_norm_coeff_le_one (G s) (hGle s)
  have hGV' : ∀ s, linearSubst M (G s) ∈ Submodule.span E I := fun s => hGV s
  have hGsp' : ∀ Q, linearSubst M Q ∈ Submodule.span E I → Q = ∑ s, coeff (β s) Q • G s :=
    fun Q hQ => hGsp Q hQ
  set G' : Fin d → MvPolynomial (Fin m) S := fun s => map T (G s) with hG'
  have hGle' : ∀ s α, ‖coeff α (G' s)‖ ≤ 1 := fun s α => by
    rw [hG']; dsimp only; rw [coeff_map, hT]; exact hGle s α
  choose Gt' hGt' using fun s => exists_map_subtype_eq_of_norm_coeff_le_one (G' s) (hGle' s)
  have hGV'' : ∀ s, linearSubst (M.map T) (G' s) ∈ Submodule.span S (map T '' I) := fun s => by
    rw [hG']; dsimp only; rw [← map_linearSubst]; exact map_mem_span_image T (hGV' s)
  have hGp' : ∀ s s', coeff (β s') (G' s) = if s = s' then 1 else 0 := fun s s' => by
    rw [hG']; dsimp only; rw [coeff_map, hGp]; split_ifs <;> simp
  have huM : IsUnit M.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular hM hMd)
  have hGsp'' : ∀ Q, linearSubst (M.map T) Q ∈ Submodule.span S (map T '' I) →
      Q = ∑ s, coeff (β s) Q • G' s := by
    intro Q hQ
    have h1 := linearSubst_inv_map_mem_span T I M huM G β hGsp' _ hQ
    rw [linearSubst_linearSubst, matrix_map_mul_map_inv T M huM, linearSubst_one] at h1
    exact eq_sum_pivot_coeff_smul_of_mem_span G' β hGp' Q h1
  set φ := residueFieldMap T hT with hφ
  have hA := spanMap_initialReductions_eq_span φ M I G Gt β hGt hGV' hGsp'
  have hB := spanMap_initialReductions_eq_span (RingHom.id (Desingularization.NonarchimedeanAnalysis.NormResidueField S)) (M.map T) (map T '' I) G' Gt' β hGt' hGV'' hGsp''
  have hC : ∀ s, map (IsLocalRing.residue (normValuationSubring S)) (Gt' s) =
      map φ (map (IsLocalRing.residue (normValuationSubring E)) (Gt s)) := by
    intro s; ext α
    rw [coeff_map, coeff_map, coeff_map, hφ, residueFieldMap_residue]
    congr 1
    apply Subtype.ext
    rw [coe_mapValuationSubring_apply]
    have h1 := congrArg (coeff α) (hGt' s)
    have h2 := congrArg (coeff α) (hGt s)
    rw [coeff_map] at h1 h2
    rw [hG'] at h1; dsimp only at h1; rw [coeff_map, ← h2] at h1
    exact h1
  have hspan : Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField S) (initialReductions (M.map T) (map T '' I)) =
      Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField S) (map φ '' initialReductions M I) := by
    rw [← spanMap_id, hB]
    change _ = spanMap φ (initialReductions M I)
    rw [hA]
    simp only [MvPolynomial.map_id, hC]
  have hW1 := isWound_congr_of_span_eq hspan
  haveI := charP_residueField (E := E) p
  haveI hSp : CharP S p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast T, CharP.cast_eq_zero, map_zero]
  have hBdd := boundedTotalDegree_initialReductions M I G Gt β hGt hGsp'
  have hPB1 := isPBasis_residue_basisInValuationRing p hu
  have hPB2 := isPBasis_residue_basisInValuationRing p hub
  have heq : (Sum.elim (fun s => φ (IsLocalRing.residue (normValuationSubring E) (basisInValuationRing p hu s)))
      (fun i => IsLocalRing.residue (normValuationSubring S) (basisInValuationRing p hub (Sum.inr i)))) =
      fun i => IsLocalRing.residue (normValuationSubring S) (basisInValuationRing p hub i) := by
    funext i; rcases i with s | i
    · show φ (IsLocalRing.residue (normValuationSubring E) (basisInValuationRing p hu s)) = IsLocalRing.residue (normValuationSubring S) (basisInValuationRing p hub (Sum.inl s))
      rw [hφ, residueFieldMap_residue]
      rfl
    · rfl
  have hWS1 := (hWoundInvariance (Desingularization.NonarchimedeanAnalysis.NormResidueField E) (Desingularization.NonarchimedeanAnalysis.NormResidueField S) φ j e m (fun s => IsLocalRing.residue (normValuationSubring E) (basisInValuationRing p hu s))
    (fun i => IsLocalRing.residue (normValuationSubring S) (basisInValuationRing p hub (Sum.inr i))) (initialReductions M I) hPB1
    (by rw [heq]; exact hPB2) hBdd).1
  exact hWS1.trans hW1.symm

end Desingularization.SemistableReduction.AdditivePolynomials.WoundnessTransport
