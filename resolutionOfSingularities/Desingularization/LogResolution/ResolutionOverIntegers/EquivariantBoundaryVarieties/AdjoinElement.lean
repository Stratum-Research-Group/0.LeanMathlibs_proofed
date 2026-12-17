import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

theorem isFractionRing_of_exists_eq_div {k L : Type u} [CommRing k] [Field L] [Algebra k L] {A : Subalgebra k L}
    (h : ∀ x : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) : IsFractionRing A L :=
  IsFractionRing.of_field (R := A) (K := L) fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := h z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem isIntegrallyClosed_of_isNormalAffineChart {k L : Type u} [CommRing k] [Field L] [Algebra k L] {A : Subalgebra k L} (hA : IsNormalAffineChart A) :
    IsIntegrallyClosed A := by
  have := isFractionRing_of_exists_eq_div hA.2.1
  exact (isIntegrallyClosed_iff L).2 fun {x} hx => ⟨⟨x, hA.2.2 x hx⟩, rfl⟩

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

def inclusionToExtension (A : Subalgebra k K) : A →+* K' := (algebraMap K K').comp A.val.toRingHom

theorem algebraMap_mem_mapToExtensionField {A : Subalgebra k K} {a : K} (ha : a ∈ A) : algebraMap K K' a ∈ mapToExtensionField (K' := K') A :=
  ⟨a, ha, rfl⟩

theorem mapToExtensionField_le_adjoinElement (A : Subalgebra k K) (μ : K') : mapToExtensionField (K' := K') A ≤ adjoinElement A μ :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_adjoinElement_self (A : Subalgebra k K) (μ : K') : μ ∈ adjoinElement A μ := Algebra.subset_adjoin (Or.inr rfl)

theorem eval₂_mem_adjoinElement (A : Subalgebra k K) (μ : K') (P : A[X]) : P.eval₂ (inclusionToExtension (K' := K') A) μ ∈ adjoinElement A μ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact (adjoinElement A μ).add_mem hp hq
  | monomial n a =>
    rw [eval₂_monomial]
    exact (adjoinElement A μ).mul_mem (mapToExtensionField_le_adjoinElement A μ (algebraMap_mem_mapToExtensionField a.2)) ((adjoinElement A μ).pow_mem (mem_adjoinElement_self A μ) n)

theorem exists_eval₂_eq_of_mem_adjoinElement (A : Subalgebra k K) (μ : K') {x : K'} (hx : x ∈ adjoinElement A μ) :
    ∃ P : A[X], P.eval₂ (inclusionToExtension (K' := K') A) μ = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨C ⟨a, ha⟩, by rw [eval₂_C]; rfl⟩
    · rw [Set.mem_singleton_iff.1 hx]; exact ⟨X, by simp⟩
  | algebraMap r =>
    refine ⟨C (algebraMap k A r), ?_⟩
    simp only [eval₂_C, inclusionToExtension, RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply k K K']; rfl
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx; obtain ⟨Q, rfl⟩ := hy; exact ⟨P + Q, eval₂_add _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx; obtain ⟨Q, rfl⟩ := hy; exact ⟨P * Q, eval₂_mul _ _⟩

theorem eval₂RingHom_injective (A : Subalgebra k K) {μ : K'} (htr : Transcendental K μ) :
    Function.Injective (eval₂RingHom (inclusionToExtension (K' := K') A) μ) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h1 : (P.map A.val.toRingHom).eval₂ (algebraMap K K') μ = 0 := by
    rw [eval₂_map]; exact hP
  have h2 : P.map A.val.toRingHom = 0 := by
    by_contra hne
    exact htr ⟨P.map A.val.toRingHom, hne, by rw [aeval_def]; exact h1⟩
  exact Polynomial.map_injective _ (fun a b h => Subtype.ext h) (by rw [h2, Polynomial.map_zero])

noncomputable def polynomialEquivAdjoin (A : Subalgebra k K) {μ : K'} (htr : Transcendental K μ) : A[X] ≃+* adjoinElement A μ :=
  RingEquiv.ofBijective ((eval₂RingHom (inclusionToExtension (K' := K') A) μ).codRestrict (adjoinElement A μ) (eval₂_mem_adjoinElement A μ))
    ⟨fun P Q h => eval₂RingHom_injective A htr (congrArg Subtype.val h), fun y => by
      obtain ⟨P, hP⟩ := exists_eval₂_eq_of_mem_adjoinElement A μ y.2
      exact ⟨P, Subtype.ext hP⟩⟩

theorem adjoinElement_fg {A : Subalgebra k K} (hA : A.FG) (μ : K') : (adjoinElement A μ).FG := by
  have h : adjoinElement A μ = mapToExtensionField (K' := K') A ⊔ Algebra.adjoin k {μ} := by
    rw [adjoinElement, Algebra.adjoin_union, Algebra.adjoin_eq]
  rw [h]
  exact (hA.map _).sup ⟨{μ}, by simp⟩

theorem exists_eq_div_adjoinElement {A : Subalgebra k K} (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) {μ : K'}
    (hadj : IntermediateField.adjoin K {μ} = ⊤) :
    ∀ x : K', ∃ a ∈ adjoinElement A μ, ∃ b ∈ adjoinElement A μ, b ≠ 0 ∧ x = a / b := by
  set B := adjoinElement A μ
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
  let E : IntermediateField K K' := F₀.toIntermediateField (fun z => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA z
    exact ⟨algebraMap K K' a, mapToExtensionField_le_adjoinElement A μ (algebraMap_mem_mapToExtensionField ha), algebraMap K K' b, mapToExtensionField_le_adjoinElement A μ (algebraMap_mem_mapToExtensionField hb),
      (_root_.map_ne_zero _).2 hb0, map_div₀ _ _ _⟩)
  have hμ : μ ∈ E := ⟨μ, mem_adjoinElement_self A μ, 1, B.one_mem, one_ne_zero, (div_one μ).symm⟩
  have hle : IntermediateField.adjoin K {μ} ≤ E := (IntermediateField.adjoin_simple_le_iff).2 hμ
  rw [hadj] at hle
  intro x
  exact hle IntermediateField.mem_top

theorem isNormalAffineChart_adjoinElement {A : Subalgebra k K} (hA : IsNormalAffineChart A) {μ : K'} (htr : Transcendental K μ)
    (hadj : IntermediateField.adjoin K {μ} = ⊤) : IsNormalAffineChart (adjoinElement A μ) := by
  have hfr := exists_eq_div_adjoinElement hA.2.1 hadj
  refine ⟨adjoinElement_fg hA.1 μ, hfr, ?_⟩
  have : IsIntegrallyClosed A := isIntegrallyClosed_of_isNormalAffineChart hA
  have : IsIntegrallyClosed (adjoinElement A μ) := IsIntegrallyClosed.of_equiv (polynomialEquivAdjoin A htr)
  have : IsFractionRing (adjoinElement A μ) K' := isFractionRing_of_exists_eq_div hfr
  intro x hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  exact y.2

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety
