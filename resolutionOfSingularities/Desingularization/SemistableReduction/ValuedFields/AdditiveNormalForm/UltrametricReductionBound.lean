import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.ReductionTransfer
open scoped NNReal Topology
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

section
variable {E H : Type u} [Field E] [Field H] {m : ℕ}

lemma lowerTriangular_map {M : Matrix (Fin m) (Fin m) E} (hM : IsLowerTriangular M) (T : E →+* H) : IsLowerTriangular (M.map T) :=
  fun a l h => by simp [Matrix.map_apply, hM a l h]

lemma diagonal_map_ne_zero {M : Matrix (Fin m) (Fin m) E} (hMd : ∀ a, M a a ≠ 0) (T : E →+* H) (a : Fin m) :
    (M.map T) a a ≠ 0 := by
  simp only [Matrix.map_apply]; exact (map_ne_zero T).2 (hMd a)

lemma transform_spec {M : Matrix (Fin m) (Fin m) E} (hM : IsLowerTriangular M) (hMd : ∀ a, M a a ≠ 0)
    (T₁ T₂ : E →+* H) (hdiag : ∀ a, T₁ (M a a) = T₂ (M a a)) :
    IsUpperTriangular (M.map T₁ * (M.map T₂)⁻¹) ∧
      (M.map T₂ * (M.map T₁)⁻¹) * (M.map T₁ * (M.map T₂)⁻¹) = 1 := by
  have hu1 : IsUnit (M.map T₁).det :=
    isUnit_iff_ne_zero.2 (det_ne_zero_of_lowerTriangular (lowerTriangular_map hM T₁) (diagonal_map_ne_zero hMd T₁))
  have hu2 : IsUnit (M.map T₂).det :=
    isUnit_iff_ne_zero.2 (det_ne_zero_of_lowerTriangular (lowerTriangular_map hM T₂) (diagonal_map_ne_zero hMd T₂))
  refine ⟨isUpperTriangular_transform (lowerTriangular_map hM T₁) (lowerTriangular_map hM T₂) (fun a => by simp [hdiag a])
    (diagonal_map_ne_zero hMd T₂), ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M.map T₁)⁻¹, Matrix.nonsing_inv_mul _ hu1,
    Matrix.one_mul, Matrix.mul_nonsing_inv _ hu2]

end

section
variable {E : Type u} [Field E] {m : ℕ}

lemma finiteDimensional_space (M : Matrix (Fin m) (Fin m) E) (hM : IsLowerTriangular M) (hMd : ∀ a, M a a ≠ 0)
    (I : Set (MvPolynomial (Fin m) E)) (hI : BoundedDegree I) :
    FiniteDimensional E (Submodule.comap (substitution M).toLinearMap (Submodule.span E I)) := by
  obtain ⟨N, hN⟩ := hI
  have h1 : Submodule.span E I ≤ restrictTotalDegree (Fin m) E N :=
    Submodule.span_le.2 fun P hP => (mem_restrictTotalDegree _ _ _).2 (hN P hP)
  have : FiniteDimensional E (Submodule.span E I) := Submodule.finiteDimensional_of_le h1
  have huM : IsUnit M.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_lowerTriangular hM hMd)
  let V := Submodule.comap (substitution M).toLinearMap (Submodule.span E I)
  let f : V →ₗ[E] Submodule.span E I :=
    LinearMap.codRestrict (Submodule.span E I) ((substitution M).toLinearMap.comp V.subtype)
      (fun x => x.2)
  refine FiniteDimensional.of_injective f fun x y hxy => ?_
  have h2 : substitution M (x : MvPolynomial (Fin m) E) = substitution M y := congrArg Subtype.val hxy
  have h3 := congrArg (substitution M⁻¹) h2
  rw [substitution_comp, substitution_comp, Matrix.mul_nonsing_inv _ huM, substitution_one, substitution_one] at h3
  exact Subtype.ext h3

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

lemma reduction_expand (M : Matrix (Fin m) (Fin m) E)
    (I : Set (MvPolynomial (Fin m) E)) {d : ℕ} (G : Fin d → MvPolynomial (Fin m) E)
    (Gt : Fin d → MvPolynomial (Fin m) (extensionIntegers E)) (β : Fin d → Fin m →₀ ℕ)
    (hGt : ∀ s, map (extensionIntegers E).subtype (Gt s) = G s)
    (hGsp : ∀ Q, substitution M Q ∈ Submodule.span E I → Q = ∑ s, coeff (β s) Q • G s)
    (Gb : MvPolynomial (Fin m) (residue E)) (hGb : Gb ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M I) :
    ∃ c : Fin d → residue E, Gb = ∑ s, c s • map (IsLocalRing.residue (extensionIntegers E)) (Gt s) := by
  obtain ⟨G0, hG0, hRed⟩ := hGb
  obtain ⟨G0t, hG0t, rfl⟩ := reduction_iff hRed
  have hexp := hGsp G0 hG0
  have hG0t' : G0t = ∑ s, G0t.coeff (β s) • Gt s := by
    apply MvPolynomial.map_injective _ (extensionIntegers E).subtype_injective
    rw [hG0t, map_sum]
    conv_lhs => rw [hexp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul_ring, hGt, ← hG0t, coeff_map]
  refine ⟨fun s => IsLocalRing.residue (extensionIntegers E) (G0t.coeff (β s)), ?_⟩
  conv_lhs => rw [hG0t']
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => map_smul_ring _ _ _

lemma bddAbove_reduction (M : Matrix (Fin m) (Fin m) E)
    (I : Set (MvPolynomial (Fin m) E)) {d : ℕ} (G : Fin d → MvPolynomial (Fin m) E)
    (Gt : Fin d → MvPolynomial (Fin m) (extensionIntegers E)) (β : Fin d → Fin m →₀ ℕ)
    (hGt : ∀ s, map (extensionIntegers E).subtype (Gt s) = G s)
    (hGsp : ∀ Q, substitution M Q ∈ Submodule.span E I → Q = ∑ s, coeff (β s) Q • G s) :
    BoundedDegree (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M I) := by
  refine ⟨Finset.univ.sup fun s => (map (IsLocalRing.residue (extensionIntegers E)) (Gt s)).totalDegree,
    fun Gb hGb => ?_⟩
  obtain ⟨c, rfl⟩ := reduction_expand M I G Gt β hGt hGsp Gb hGb
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_mono_fun fun s _ => ?_)
  exact totalDegree_smul_le _ _

end

section

lemma exists_of_ultrametric {ι : Type*} [Finite ι] (U : Ultrafilter ℕ) (P : ℕ → ι → Prop)
    (h : ∀ n, ∃ i, P n i) : ∃ i, {n | P n i} ∈ U := by
  have hu : (⋃ i ∈ (Set.univ : Set ι), {n | P n i}) = Set.univ := by
    ext n; simpa using h n
  have hmem : (⋃ i ∈ (Set.univ : Set ι), {n | P n i}) ∈ U := by
    rw [hu]; exact Filter.univ_mem
  obtain ⟨i, _, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 hmem
  exact ⟨i, hi⟩

lemma tendsto_hyperbola {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1 / ((n : ℝ) + 1)) :
    Filter.Tendsto f (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 0) :=
  (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat h0 h1).mono_left
    (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension
