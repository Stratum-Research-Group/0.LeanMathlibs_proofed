import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PolynomialChartAdjoin
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

theorem isIntegrallyClosed_mvPolynomial_fin {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => IsIntegrallyClosed.of_equiv (isEmptyAlgEquiv R (Fin 0)).toRingEquiv.symm
  | n + 1 => by
    have := isIntegrallyClosed_mvPolynomial_fin (R := R) n
    exact IsIntegrallyClosed.of_equiv (finSuccEquiv R n).toRingEquiv.symm

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem eval₂_mem_polynomialChart (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') (P : MvPolynomial (Fin l) A) :
    P.eval₂ (CubeVariety.inclusionToExtension (K' := K') A) v ∈ polynomialChart A v := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact Algebra.subset_adjoin (Or.inl ⟨a, a.2, rfl⟩)
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | mul_X p i hp => rw [eval₂_mul, eval₂_X]; exact mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem exists_eval₂_eq_of_mem_polynomialChart (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') {x : K'} (hx : x ∈ polynomialChart A v) :
    ∃ P : MvPolynomial (Fin l) A, P.eval₂ (CubeVariety.inclusionToExtension (K' := K') A) v = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨C ⟨a, ha⟩, by rw [eval₂_C]; rfl⟩
    · exact ⟨X i, by rw [eval₂_X]⟩
  | algebraMap r =>
    refine ⟨C (algebraMap k A r), ?_⟩
    simp only [eval₂_C, CubeVariety.inclusionToExtension, RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply k K K']; rfl
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx; obtain ⟨Q, rfl⟩ := hy; exact ⟨P + Q, eval₂_add _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx; obtain ⟨Q, rfl⟩ := hy; exact ⟨P * Q, eval₂_mul _ _⟩

theorem eval₂Hom_inclusionToExtension_injective (A : Subalgebra k K) {l : ℕ} {v : Fin l → K'} (hind : AlgebraicIndependent K v) :
    Function.Injective (eval₂Hom (CubeVariety.inclusionToExtension (K' := K') A) v) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h1 : aeval v (P.map A.val.toRingHom) = 0 := by
    rw [aeval_def, eval₂_map]; exact hP
  have h2 : P.map A.val.toRingHom = 0 :=
    (injective_iff_map_eq_zero _).1 (algebraicIndependent_iff_injective_aeval.1 hind) _ h1
  exact MvPolynomial.map_injective _ (fun a b h => Subtype.ext h) (by rw [h2, map_zero])

noncomputable def mvPolynomialEquivPolynomialChart (A : Subalgebra k K) {l : ℕ} {v : Fin l → K'} (hind : AlgebraicIndependent K v) :
    MvPolynomial (Fin l) A ≃+* polynomialChart A v :=
  RingEquiv.ofBijective ((eval₂Hom (CubeVariety.inclusionToExtension (K' := K') A) v).codRestrict (polynomialChart A v) (eval₂_mem_polynomialChart A v))
    ⟨fun P Q h => eval₂Hom_inclusionToExtension_injective A hind (congrArg Subtype.val h), fun y => by
      obtain ⟨P, hP⟩ := exists_eval₂_eq_of_mem_polynomialChart A v y.2
      exact ⟨P, Subtype.ext hP⟩⟩

theorem polynomialChart_fg {A : Subalgebra k K} (hA : A.FG) {l : ℕ} (v : Fin l → K') : (polynomialChart A v).FG := by
  have h : polynomialChart A v = mapToExtensionField (K' := K') A ⊔ Algebra.adjoin k (Set.range v) := by
    rw [polynomialChart, Algebra.adjoin_union, Algebra.adjoin_eq]
  rw [h]
  classical
  exact (hA.map _).sup ⟨Finset.univ.image v, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩

theorem polynomialChart_exists_eq_div {A : Subalgebra k K} (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) {l : ℕ}
    {v : Fin l → K'} (hgen : IntermediateField.adjoin K (Set.range v) = ⊤) :
    ∀ x : K', ∃ a ∈ polynomialChart A v, ∃ b ∈ polynomialChart A v, b ≠ 0 ∧ x = a / b := by
  set B := polynomialChart A v
  let F₀ : Subfield K' :=
    { carrier := {x | ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b}
      zero_mem' := ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp⟩
      one_mem' := ⟨1, B.one_mem, 1, B.one_mem, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
          mul_ne_zero hb0 hd0, div_add_div a c hb0 hd0⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, mul_ne_zero hb0 hd0, div_mul_div_comm a b c d⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        exact ⟨-a, B.neg_mem ha, b, hb, hb0, (neg_div b a).symm⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [ha0]⟩
        · exact ⟨b, hb, a, ha, ha0, inv_div a b⟩ }
  have hup : ∀ a ∈ A, algebraMap K K' a ∈ B := fun a ha =>
    Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField ha))
  let E : IntermediateField K K' := F₀.toIntermediateField (fun z => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA z
    exact ⟨algebraMap K K' a, hup a ha, algebraMap K K' b, hup b hb, (_root_.map_ne_zero _).2 hb0,
      map_div₀ _ _ _⟩)
  have hv : Set.range v ⊆ E := by
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩), 1, B.one_mem, one_ne_zero, (div_one _).symm⟩
  have hle : IntermediateField.adjoin K (Set.range v) ≤ E := IntermediateField.adjoin_le_iff.2 hv
  rw [hgen] at hle
  intro x
  exact hle IntermediateField.mem_top

theorem isNormalAffineChart_polynomialChart {A : Subalgebra k K} (hA : IsNormalAffineChart A) {l : ℕ} {v : Fin l → K'} (hind : AlgebraicIndependent K v)
    (hgen : IntermediateField.adjoin K (Set.range v) = ⊤) : IsNormalAffineChart (polynomialChart A v) := by
  have hfr := polynomialChart_exists_eq_div hA.2.1 hgen
  refine ⟨polynomialChart_fg hA.1 v, hfr, ?_⟩
  have : IsIntegrallyClosed A := CubeVariety.isIntegrallyClosed_of_isNormalAffineChart hA
  have : IsIntegrallyClosed (MvPolynomial (Fin l) A) := isIntegrallyClosed_mvPolynomial_fin l
  have : IsIntegrallyClosed (polynomialChart A v) := IsIntegrallyClosed.of_equiv (mvPolynomialEquivPolynomialChart A hind)
  have : IsFractionRing (polynomialChart A v) K' := CubeVariety.isFractionRing_of_exists_eq_div hfr
  intro x hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  exact y.2
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
