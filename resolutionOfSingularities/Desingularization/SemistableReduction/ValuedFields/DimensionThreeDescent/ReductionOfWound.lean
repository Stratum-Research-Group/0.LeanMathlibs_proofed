import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.TorusIntegralModel
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.WoundTorus

variable {p : ℕ} [hp : Fact p.Prime]

lemma reduction_substitution {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}
    (ht : Matrix (Fin m) (Fin m) (extensionIntegers E)) {G : MvPolynomial (Fin m) E}
    {Gb : MvPolynomial (Fin m) (residue E)} (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.reduction (G : MvPowerSeries (Fin m) E) Gb) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.reduction ((substitution (ht.map (extensionIntegers E).subtype) G : MvPolynomial (Fin m) E) : MvPowerSeries (Fin m) E)
      (substitution (ht.map (IsLocalRing.residue (extensionIntegers E))) Gb) := by
  obtain ⟨Gt, hGt, rfl⟩ := reduction_iff h
  rw [← hGt, ← map_substitution, ← map_substitution]
  exact reduction_of rfl

theorem reduction_of_isWound (hIsSeparablyWound : IsSeparablyWound.{u} p) {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]
    {j m : ℕ} (u : Fin j → E) (c : Fin m → E) (M M' : Matrix (Fin m) (Fin m) E)
    (I : Set (MvPolynomial (Fin m) E)) (hu : IsOrthogonalBasis p u) (hc : ∀ a, c a ≠ 0)
    (hM : IsFramedIn ⊤ c M) (hM' : IsFramedIn ⊤ c M') (hW : LiesWithin M M' 1) (hI : BoundedDegree I) :
    IsWound (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M I) ↔ IsWound (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M' I) := by
  have hLM : IsLowerTriangular M := hM.2.1
  have hLM' : IsLowerTriangular M' := hM'.2.1
  have hMd : ∀ a, M a a ≠ 0 := fun a => by rw [hM.1]; exact hc a
  have hM'd : ∀ a, M' a a ≠ 0 := fun a => by rw [hM'.1]; exact hc a
  have huM : IsUnit M.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_lowerTriangular hLM hMd)
  have huM' : IsUnit M'.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_lowerTriangular hLM' hM'd)
  set g := M' * M⁻¹ with hg
  set gi := M * M'⁻¹ with hgi
  have hgUT : IsUpperTriangular g := isUpperTriangular_transform hLM' hLM (fun a => by rw [hM'.1, hM.1]) hMd
  have hgM : g * M = M' := by
    rw [hg, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huM, Matrix.mul_one]
  have hgiM' : gi * M' = M := by
    rw [hgi, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huM', Matrix.mul_one]
  have hgig : gi * g = 1 := by
    rw [hgi, hg, Matrix.mul_assoc, ← Matrix.mul_assoc M'⁻¹, Matrix.nonsing_inv_mul _ huM',
      Matrix.one_mul, Matrix.mul_nonsing_inv _ huM]
  let gt : Matrix (Fin m) (Fin m) (extensionIntegers E) := fun a l => ⟨g a l, mem_integers.2 (hW a l).2⟩
  let git : Matrix (Fin m) (Fin m) (extensionIntegers E) := fun a l => ⟨gi a l, mem_integers.2 (hW a l).1⟩
  have hgt : gt.map (extensionIntegers E).subtype = g := by ext a l; rfl
  have hgit : git.map (extensionIntegers E).subtype = gi := by ext a l; rfl
  have hgigt : git * gt = 1 := by
    have h1 : (git * gt).map (extensionIntegers E).subtype =
        (1 : Matrix (Fin m) (Fin m) (extensionIntegers E)).map (extensionIntegers E).subtype := by
      rw [Matrix.map_mul, hgt, hgit, hgig, Matrix.map_one _ (map_zero _) (map_one _)]
    ext a l
    exact congrFun (congrFun h1 a) l
  set gb := gt.map (IsLocalRing.residue (extensionIntegers E)) with hgb
  set gib := git.map (IsLocalRing.residue (extensionIntegers E)) with hgib
  have hgbUT : IsUpperTriangular gb := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · show IsLocalRing.residue (extensionIntegers E) (gt a a) = 1
      have : gt a a = 1 := Subtype.ext (hgUT.1 a)
      rw [this, map_one]
    · show IsLocalRing.residue (extensionIntegers E) (gt a l) = 0
      have : gt a l = 0 := Subtype.ext (hgUT.2 a l hal)
      rw [this, map_zero]
  have hgibgb : gib * gb = 1 := by
    rw [hgib, hgb, ← Matrix.map_mul, hgigt, Matrix.map_one _ (map_zero _) (map_one _)]
  have hset : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M I = substitution gb '' Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M' I := by
    ext Gb; constructor
    · rintro ⟨G, hG, hR⟩
      refine ⟨substitution gib Gb, ⟨substitution gi G, ?_, ?_⟩, ?_⟩
      · rw [substitution_comp, hgiM']; exact hG
      · rw [← hgit]; exact reduction_substitution git hR
      · rw [substitution_comp, hgibgb, substitution_one]
    · rintro ⟨Gb', ⟨G, hG, hR⟩, rfl⟩
      refine ⟨substitution g G, ?_, ?_⟩
      · rw [substitution_comp, hgM]; exact hG
      · rw [← hgt]; exact reduction_substitution gt hR
  obtain ⟨d, G, β, -, hGle, -, hGsp⟩ := exists_reduced_basis _ _ (finiteDimensional_space M' hLM' hM'd I hI) le_rfl
  choose Gt hGt using fun s => lift_integers (G s) (hGle s)
  have hBdd := bddAbove_reduction M' I G Gt β hGt (fun Q hQ => hGsp Q hQ)
  haveI := charP_residueField (E := E) p
  have hu0 := orthogonalPowerBasis_coeff_zero u hu
  have hPB1 := isBounded_residue p hu
  have hPB2 := isBounded_residue p hu0
  have heq : (Sum.elim (fun s => (RingHom.id (residue E)) (IsLocalRing.residue (extensionIntegers E) (ringUnit p hu s)))
      (Fin.elim0 : Fin 0 → residue E)) = fun i => IsLocalRing.residue (extensionIntegers E) (ringUnit p hu0 i) := by
    funext i; rcases i with s | i
    · rfl
    · exact i.elim0
  have hWS2 := (hIsSeparablyWound (residue E) (residue E) (RingHom.id _) j 0 m
    (fun s => IsLocalRing.residue (extensionIntegers E) (ringUnit p hu s))
    Fin.elim0 (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M' I) hPB1 (by rw [heq]; exact hPB2) hBdd).2 gb hgbUT
  rw [hset]
  exact hWS2.symm

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.WoundTorus
