import Desingularization.SemistableReduction.WeightedGaussCompletion.ValuationSubringMap
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.WoundnessTransport

variable {p : ℕ} [hp : Fact p.Prime]

lemma reduction_linearSubst {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}
    (ht : Matrix (Fin m) (Fin m) (normValuationSubring E)) {G : MvPolynomial (Fin m) E}
    {Gb : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)} (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin m) E) Gb) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((linearSubst (ht.map (normValuationSubring E).subtype) G : MvPolynomial (Fin m) E) : MvPowerSeries (Fin m) E)
      (linearSubst (ht.map (IsLocalRing.residue (normValuationSubring E))) Gb) := by
  obtain ⟨Gt, hGt, rfl⟩ := exists_integral_lift_of_reduction h
  rw [← hGt, ← map_linearSubst, ← map_linearSubst]
  exact reduction_of_map_subtype_eq rfl

theorem isWound_initialReductions_iff_of_dist_le_one (hWoundInvariance : WoundInvariance.{u} p) {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]
    {j m : ℕ} (u : Fin j → E) (c : Fin m → E) (M M' : Matrix (Fin m) (Fin m) E)
    (I : Set (MvPolynomial (Fin m) E)) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hc : ∀ a, c a ≠ 0)
    (hM : IsLowerTriangularWithDiagIn ⊤ c M) (hM' : IsLowerTriangularWithDiagIn ⊤ c M') (hW : MatrixDistLe M M' 1) (hI : BoundedTotalDegree I) :
    IsWound (initialReductions M I) ↔ IsWound (initialReductions M' I) := by
  have hLM : IsLowerTriangular M := hM.2.1
  have hLM' : IsLowerTriangular M' := hM'.2.1
  have hMd : ∀ a, M a a ≠ 0 := fun a => by rw [hM.1]; exact hc a
  have hM'd : ∀ a, M' a a ≠ 0 := fun a => by rw [hM'.1]; exact hc a
  have huM : IsUnit M.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular hLM hMd)
  have huM' : IsUnit M'.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular hLM' hM'd)
  set g := M' * M⁻¹ with hg
  set gi := M * M'⁻¹ with hgi
  have hgUT : IsUnitriangular g := isUnitriangular_mul_inv_of_diag_eq hLM' hLM (fun a => by rw [hM'.1, hM.1]) hMd
  have hgM : g * M = M' := by
    rw [hg, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huM, Matrix.mul_one]
  have hgiM' : gi * M' = M := by
    rw [hgi, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huM', Matrix.mul_one]
  have hgig : gi * g = 1 := by
    rw [hgi, hg, Matrix.mul_assoc, ← Matrix.mul_assoc M'⁻¹, Matrix.nonsing_inv_mul _ huM',
      Matrix.one_mul, Matrix.mul_nonsing_inv _ huM]
  let gt : Matrix (Fin m) (Fin m) (normValuationSubring E) := fun a l => ⟨g a l, mem_normValuationSubring_iff.2 (hW a l).2⟩
  let git : Matrix (Fin m) (Fin m) (normValuationSubring E) := fun a l => ⟨gi a l, mem_normValuationSubring_iff.2 (hW a l).1⟩
  have hgt : gt.map (normValuationSubring E).subtype = g := by ext a l; rfl
  have hgit : git.map (normValuationSubring E).subtype = gi := by ext a l; rfl
  have hgigt : git * gt = 1 := by
    have h1 : (git * gt).map (normValuationSubring E).subtype = (1 : Matrix (Fin m) (Fin m) (normValuationSubring E)).map (normValuationSubring E).subtype := by
      rw [Matrix.map_mul, hgt, hgit, hgig, Matrix.map_one _ (map_zero _) (map_one _)]
    ext a l
    exact congrFun (congrFun h1 a) l
  set gb := gt.map (IsLocalRing.residue (normValuationSubring E)) with hgb
  set gib := git.map (IsLocalRing.residue (normValuationSubring E)) with hgib
  have hgbUT : IsUnitriangular gb := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · show IsLocalRing.residue (normValuationSubring E) (gt a a) = 1
      have : gt a a = 1 := Subtype.ext (hgUT.1 a)
      rw [this, map_one]
    · show IsLocalRing.residue (normValuationSubring E) (gt a l) = 0
      have : gt a l = 0 := Subtype.ext (hgUT.2 a l hal)
      rw [this, map_zero]
  have hgibgb : gib * gb = 1 := by
    rw [hgib, hgb, ← Matrix.map_mul, hgigt, Matrix.map_one _ (map_zero _) (map_one _)]
  have hset : initialReductions M I = linearSubst gb '' initialReductions M' I := by
    ext Gb; constructor
    · rintro ⟨G, hG, hR⟩
      refine ⟨linearSubst gib Gb, ⟨linearSubst gi G, ?_, ?_⟩, ?_⟩
      · rw [linearSubst_linearSubst, hgiM']; exact hG
      · rw [← hgit]; exact reduction_linearSubst git hR
      · rw [linearSubst_linearSubst, hgibgb, linearSubst_one]
    · rintro ⟨Gb', ⟨G, hG, hR⟩, rfl⟩
      refine ⟨linearSubst g G, ?_, ?_⟩
      · rw [linearSubst_linearSubst, hgM]; exact hG
      · rw [← hgt]; exact reduction_linearSubst gt hR
  obtain ⟨d, G, β, -, hGle, -, hGsp⟩ := hasPivotBasis_of_finrank_le _ _ (finiteDimensional_comap_linearSubst_span M' hLM' hM'd I hI) le_rfl
  choose Gt hGt using fun s => exists_map_subtype_eq_of_norm_coeff_le_one (G s) (hGle s)
  have hBdd := boundedTotalDegree_initialReductions M' I G Gt β hGt (fun Q hQ => hGsp Q hQ)
  haveI := charP_residueField (E := E) p
  have hu0 := orthogonalPBasis_sum_elim_empty u hu
  have hPB1 := isPBasis_residue_basisInValuationRing p hu
  have hPB2 := isPBasis_residue_basisInValuationRing p hu0
  have heq : (Sum.elim (fun s => (RingHom.id (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (IsLocalRing.residue (normValuationSubring E) (basisInValuationRing p hu s)))
      (Fin.elim0 : Fin 0 → Desingularization.NonarchimedeanAnalysis.NormResidueField E)) = fun i => IsLocalRing.residue (normValuationSubring E) (basisInValuationRing p hu0 i) := by
    funext i; rcases i with s | i
    · rfl
    · exact i.elim0
  have hWS2 := (hWoundInvariance (Desingularization.NonarchimedeanAnalysis.NormResidueField E) (Desingularization.NonarchimedeanAnalysis.NormResidueField E) (RingHom.id _) j 0 m (fun s => IsLocalRing.residue (normValuationSubring E) (basisInValuationRing p hu s))
    Fin.elim0 (initialReductions M' I) hPB1 (by rw [heq]; exact hPB2) hBdd).2 gb hgbUT
  rw [hset]
  exact hWS2.symm

end Desingularization.SemistableReduction.AdditivePolynomials.WoundnessTransport
