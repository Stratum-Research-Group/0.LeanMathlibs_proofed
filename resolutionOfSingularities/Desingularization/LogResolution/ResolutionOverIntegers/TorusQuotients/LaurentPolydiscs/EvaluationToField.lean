import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def laurentSubalgebra (A : Subalgebra k K) (πB : A) {l : ℕ} (v : Fin l → K') : Subalgebra k K' :=
  Algebra.adjoin k (Set.range (fun a : A => algebraMap K K' (a : K)) ∪ {(algebraMap K K' (πB : K))⁻¹} ∪
    Set.range v ∪ Set.range (fun i => (v i)⁻¹))

noncomputable def evalToField (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') : MvPolynomial (Fin l) A →+* K' :=
  MvPolynomial.eval₂Hom ((algebraMap K K').comp A.val.toRingHom) v

theorem evalToField_eq_aeval_comp_map (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') :
    evalToField A v = (MvPolynomial.aeval (R := K) v).toRingHom.comp (MvPolynomial.map A.val.toRingHom) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [evalToField]
  · intro i
    simp [evalToField]

theorem evalToField_injective_of_algebraicIndependent (A : Subalgebra k K) {l : ℕ} {v : Fin l → K'} (hv : AlgebraicIndependent K v) :
    Function.Injective (evalToField A v) := by
  rw [evalToField_eq_aeval_comp_map]
  exact (algebraicIndependent_iff_injective_aeval.mp hv).comp
    (MvPolynomial.map_injective _ Subtype.val_injective)

theorem evalToField_C (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') (a : A) :
    evalToField A v (MvPolynomial.C a) = algebraMap K K' (a : K) := by
  simp [evalToField]

theorem evalToField_X (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') (i : Fin l) :
    evalToField A v (MvPolynomial.X i) = v i := by
  simp [evalToField]

theorem evalToField_mem_laurentSubalgebra (A : Subalgebra k K) (πB : A) {l : ℕ} (v : Fin l → K') (f : MvPolynomial (Fin l) A) :
    evalToField A v f ∈ laurentSubalgebra A πB v := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [evalToField_C]
    exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))
  | add f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul, evalToField_X]
    exact mul_mem hf (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))

noncomputable def evalToLaurentSubalgebra (A : Subalgebra k K) (πB : A) {l : ℕ} (v : Fin l → K') :
    MvPolynomial (Fin l) A →+* laurentSubalgebra A πB v :=
  (evalToField A v).codRestrict (laurentSubalgebra A πB v) (evalToField_mem_laurentSubalgebra A πB v)

@[simp] theorem coe_evalToLaurentSubalgebra (A : Subalgebra k K) (πB : A) {l : ℕ} (v : Fin l → K') (f : MvPolynomial (Fin l) A) :
    ((evalToLaurentSubalgebra A πB v f : laurentSubalgebra A πB v) : K') = evalToField A v f := rfl

noncomputable def constMulProdX (A : Subalgebra k K) (πB : A) (l : ℕ) : MvPolynomial (Fin l) A :=
  MvPolynomial.C πB * ∏ i, MvPolynomial.X i

theorem evalToField_constMulProdX (A : Subalgebra k K) (πB : A) {l : ℕ} (v : Fin l → K') :
    evalToField A v (constMulProdX A πB l) = algebraMap K K' (πB : K) * ∏ i, v i := by
  simp [constMulProdX, evalToField_C, evalToField_X, map_prod]

theorem inv_constMulProdX_mem_laurentSubalgebra (A : Subalgebra k K) (πB : A) {l : ℕ} (v : Fin l → K') :
    (algebraMap K K' (πB : K))⁻¹ * ∏ i, (v i)⁻¹ ∈ laurentSubalgebra A πB v :=
  mul_mem (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr rfl))))
    (prod_mem fun i _ => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem exists_mul_pow_constMulProdX_eq_evalToField (A : Subalgebra k K) (πB : A) {l : ℕ} (v : Fin l → K') (hπ : (πB : K) ≠ 0)
    (hv : ∀ i, v i ≠ 0) (z : K') (hz : z ∈ laurentSubalgebra A πB v) :
    ∃ (f : MvPolynomial (Fin l) A) (m : ℕ), z * (evalToField A v (constMulProdX A πB l)) ^ m = evalToField A v f := by
  have hπ' : algebraMap K K' (πB : K) ≠ 0 := (map_ne_zero_iff _ (algebraMap K K').injective).mpr hπ
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, rfl⟩ | hx) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C a, 0, by simp [evalToField_C]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨∏ i, MvPolynomial.X i, 1, ?_⟩
      rw [evalToField_constMulProdX, pow_one, map_prod]
      simp only [evalToField_X]
      field_simp
    · exact ⟨MvPolynomial.X i, 0, by simp [evalToField_X]⟩
    · refine ⟨MvPolynomial.C πB * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j, 1, ?_⟩
      rw [evalToField_constMulProdX, pow_one, map_mul, map_prod, evalToField_C]
      simp only [evalToField_X]
      rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i)]
      field_simp [hv i]
  | algebraMap r =>
    refine ⟨MvPolynomial.C (algebraMap k A r), 0, ?_⟩
    rw [evalToField_C, pow_zero, mul_one]
    simp [← IsScalarTower.algebraMap_apply]
  | add x y _ _ hx hy =>
    obtain ⟨f, m, hf⟩ := hx
    obtain ⟨g, n, hg⟩ := hy
    refine ⟨f * constMulProdX A πB l ^ n + g * constMulProdX A πB l ^ m, m + n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hf, ← hg, pow_add]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨f, m, hf⟩ := hx
    obtain ⟨g, n, hg⟩ := hy
    refine ⟨f * g, m + n, ?_⟩
    rw [map_mul, ← hf, ← hg, pow_add]
    ring

theorem isLocalization_laurentSubalgebra (A : Subalgebra k K) (πB : A) {l : ℕ} (v : Fin l → K') (hπ : (πB : K) ≠ 0)
    (hv : AlgebraicIndependent K v) :
    let _ := (evalToLaurentSubalgebra A πB v).toAlgebra
    IsLocalization (Submonoid.powers (constMulProdX A πB l)) (laurentSubalgebra A πB v) := by
  letI := (evalToLaurentSubalgebra A πB v).toAlgebra
  have hv0 : ∀ i, v i ≠ 0 := fun i => hv.ne_zero i
  have hπ' : algebraMap K K' (πB : K) ≠ 0 := (map_ne_zero_iff _ (algebraMap K K').injective).mpr hπ
  have hU : IsUnit (evalToLaurentSubalgebra A πB v (constMulProdX A πB l)) := by
    refine IsUnit.of_mul_eq_one ⟨_, inv_constMulProdX_mem_laurentSubalgebra A πB v⟩ (Subtype.ext ?_)
    simp only [Subalgebra.coe_mul, coe_evalToLaurentSubalgebra, evalToField_constMulProdX, Subalgebra.coe_one]
    rw [Finset.prod_inv_distrib]
    field_simp [Finset.prod_ne_zero_iff.mpr fun i _ => hv0 i]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (evalToLaurentSubalgebra A πB v (constMulProdX A πB l ^ n))
    rw [map_pow]
    exact hU.pow n
  · rintro ⟨z, hz⟩
    obtain ⟨f, m, hf⟩ := exists_mul_pow_constMulProdX_eq_evalToField A πB v hπ hv0 z hz
    refine ⟨⟨f, ⟨_, m, rfl⟩⟩, Subtype.ext ?_⟩
    change z * evalToField A v (constMulProdX A πB l ^ m) = evalToField A v f
    rw [map_pow]
    exact hf
  · intro x y h
    refine ⟨1, ?_⟩
    have : evalToField A v x = evalToField A v y := congrArg Subtype.val h
    rw [evalToField_injective_of_algebraicIndependent A hv this]
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation
