import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.OrthonormalPBasis.FrameReductionLift
open scoped NNReal Topology
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.PivotBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {E H : Type u} [Field E] [Field H] {m : ℕ}

lemma isLowerTriangular_map {M : Matrix (Fin m) (Fin m) E} (hM : IsLowerTriangular M) (T : E →+* H) : IsLowerTriangular (M.map T) :=
  fun a l h => by simp [Matrix.map_apply, hM a l h]

lemma map_apply_diag_ne_zero {M : Matrix (Fin m) (Fin m) E} (hMd : ∀ a, M a a ≠ 0) (T : E →+* H) (a : Fin m) :
    (M.map T) a a ≠ 0 := by
  simp only [Matrix.map_apply]
  exact (map_ne_zero T).2 (hMd a)

lemma isLowerUnitriangular_mul_inv_and_mul_eq_one {M : Matrix (Fin m) (Fin m) E} (hM : IsLowerTriangular M) (hMd : ∀ a, M a a ≠ 0)
    (T₁ T₂ : E →+* H) (hdiag : ∀ a, T₁ (M a a) = T₂ (M a a)) :
    IsLowerUnitriangular (M.map T₁ * (M.map T₂)⁻¹) ∧
      (M.map T₂ * (M.map T₁)⁻¹) * (M.map T₁ * (M.map T₂)⁻¹) = 1 := by
  have hu1 : IsUnit (M.map T₁).det :=
    isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular (isLowerTriangular_map hM T₁) (map_apply_diag_ne_zero hMd T₁))
  have hu2 : IsUnit (M.map T₂).det :=
    isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular (isLowerTriangular_map hM T₂) (map_apply_diag_ne_zero hMd T₂))
  refine ⟨isLowerUnitriangular_mul_inv_of_diag_eq (isLowerTriangular_map hM T₁) (isLowerTriangular_map hM T₂) (fun a => by simp [hdiag a])
    (map_apply_diag_ne_zero hMd T₂), ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M.map T₁)⁻¹, Matrix.nonsing_inv_mul _ hu1,
    Matrix.one_mul, Matrix.mul_nonsing_inv _ hu2]

end

section
variable {E : Type u} [Field E] {m : ℕ}

lemma finiteDimensional_comap_linearSubst_span (M : Matrix (Fin m) (Fin m) E) (hM : IsLowerTriangular M) (hMd : ∀ a, M a a ≠ 0)
    (I : Set (MvPolynomial (Fin m) E)) (hI : TotalDegreeBounded I) :
    FiniteDimensional E (Submodule.comap (linearSubst M).toLinearMap (Submodule.span E I)) := by
  obtain ⟨N, hN⟩ := hI
  have h1 : Submodule.span E I ≤ restrictTotalDegree (Fin m) E N :=
    Submodule.span_le.2 fun P hP => (mem_restrictTotalDegree _ _ _).2 (hN P hP)
  have : FiniteDimensional E (Submodule.span E I) := Submodule.finiteDimensional_of_le h1
  have huM : IsUnit M.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular hM hMd)
  let V := Submodule.comap (linearSubst M).toLinearMap (Submodule.span E I)
  let f : V →ₗ[E] Submodule.span E I :=
    LinearMap.codRestrict (Submodule.span E I) ((linearSubst M).toLinearMap.comp V.subtype)
      (fun x => x.2)
  refine FiniteDimensional.of_injective f fun x y hxy => ?_
  have h2 : linearSubst M (x : MvPolynomial (Fin m) E) = linearSubst M y := congrArg Subtype.val hxy
  have h3 := congrArg (linearSubst M⁻¹) h2
  rw [linearSubst_linearSubst, linearSubst_linearSubst, Matrix.mul_nonsing_inv _ huM, linearSubst_one, linearSubst_one] at h3
  exact Subtype.ext h3

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

lemma exists_eq_sum_smul_of_mem_frameReduction (M : Matrix (Fin m) (Fin m) E)
    (I : Set (MvPolynomial (Fin m) E)) {d : ℕ} (G : Fin d → MvPolynomial (Fin m) E)
    (Gt : Fin d → MvPolynomial (Fin m) (normValuationSubring E)) (β : Fin d → Fin m →₀ ℕ)
    (hGt : ∀ s, map (normValuationSubring E).subtype (Gt s) = G s)
    (hGsp : ∀ Q, linearSubst M Q ∈ Submodule.span E I → Q = ∑ s, coeff (β s) Q • G s)
    (Gb : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (hGb : Gb ∈ frameReduction M I) :
    ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.NormResidueField E, Gb = ∑ s, c s • map (IsLocalRing.residue (normValuationSubring E)) (Gt s) := by
  obtain ⟨G0, hG0, hRed⟩ := hGb
  obtain ⟨G0t, hG0t, rfl⟩ := exists_lift_of_isReduction hRed
  have hexp := hGsp G0 hG0
  have hG0t' : G0t = ∑ s, G0t.coeff (β s) • Gt s := by
    apply MvPolynomial.map_injective _ (normValuationSubring E).subtype_injective
    rw [hG0t, map_sum]
    conv_lhs => rw [hexp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul_eq_apply_smul_map, hGt, ← hG0t, coeff_map]
  refine ⟨fun s => IsLocalRing.residue (normValuationSubring E) (G0t.coeff (β s)), ?_⟩
  conv_lhs => rw [hG0t']
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => map_smul_eq_apply_smul_map _ _ _

lemma totalDegreeBounded_frameReduction (M : Matrix (Fin m) (Fin m) E)
    (I : Set (MvPolynomial (Fin m) E)) {d : ℕ} (G : Fin d → MvPolynomial (Fin m) E)
    (Gt : Fin d → MvPolynomial (Fin m) (normValuationSubring E)) (β : Fin d → Fin m →₀ ℕ)
    (hGt : ∀ s, map (normValuationSubring E).subtype (Gt s) = G s)
    (hGsp : ∀ Q, linearSubst M Q ∈ Submodule.span E I → Q = ∑ s, coeff (β s) Q • G s) :
    TotalDegreeBounded (frameReduction M I) := by
  refine ⟨Finset.univ.sup fun s => (map (IsLocalRing.residue (normValuationSubring E)) (Gt s)).totalDegree,
    fun Gb hGb => ?_⟩
  obtain ⟨c, rfl⟩ := exists_eq_sum_smul_of_mem_frameReduction M I G Gt β hGt hGsp Gb hGb
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_mono_fun fun s _ => ?_)
  exact totalDegree_smul_le _ _

end

section

lemma exists_setOf_mem_ultrafilter_of_finite {ι : Type*} [Finite ι] (U : Ultrafilter ℕ) (P : ℕ → ι → Prop)
    (h : ∀ n, ∃ i, P n i) : ∃ i, {n | P n i} ∈ U := by
  have hu : (⋃ i ∈ (Set.univ : Set ι), {n | P n i}) = Set.univ := by
    ext n
    simpa using h n
  have hmem : (⋃ i ∈ (Set.univ : Set ι), {n | P n i}) ∈ U := by
    rw [hu]
    exact Filter.univ_mem
  obtain ⟨i, _, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 hmem
  exact ⟨i, hi⟩

lemma tendsto_hyperfilter_zero_of_le_inv_succ {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1 / ((n : ℝ) + 1)) :
    Filter.Tendsto f (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 0) :=
  (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat h0 h1).mono_left
    (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end
end Desingularization.LogResolution.AdditivePolynomials.PivotBasis
