import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealIntegralClosureComap
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AdjoinElement
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

section
variable {k K L : Type u} [CommRing k] [Field K] [Algebra k K] [Field L] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L]

def polynomialChart (A : Subalgebra k K) {n : ℕ} (w : Fin n → L) : Subalgebra k L :=
  Algebra.adjoin k (((mapToExtensionField (K' := L) A : Subalgebra k L) : Set L) ∪ Set.range w)

theorem eval₂_mem_polynomialChart (A : Subalgebra k K) {n : ℕ} (w : Fin n → L) (p : MvPolynomial (Fin n) A) :
    eval₂ (CubeVariety.inclusionToExtension (K' := L) A) w p ∈ polynomialChart A w := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField a.2))
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_X]
    exact mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem exists_eval₂_eq_of_mem_polynomialChart (A : Subalgebra k K) {n : ℕ} (w : Fin n → L) {x : L} (hx : x ∈ polynomialChart A w) :
    ∃ p : MvPolynomial (Fin n) A, eval₂ (CubeVariety.inclusionToExtension (K' := L) A) w p = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨C ⟨a, ha⟩, by rw [eval₂_C]; rfl⟩
    · exact ⟨X i, by rw [eval₂_X]⟩
  | algebraMap r =>
    refine ⟨C (algebraMap k A r), ?_⟩
    simp only [eval₂_C, CubeVariety.inclusionToExtension, RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply k K L]; rfl
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, eval₂_add _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P * Q, eval₂_mul _ _⟩

theorem eval₂Hom_injective_of_algebraicIndependent (A : Subalgebra k K) {n : ℕ} {w : Fin n → L} (hind : AlgebraicIndependent K w) :
    Function.Injective (eval₂Hom (CubeVariety.inclusionToExtension (K' := L) A) w) := by
  intro p q h
  have h' : aeval w (map A.val.toRingHom p) = aeval w (map A.val.toRingHom q) := by
    simp only [aeval_def, eval₂_map]
    exact h
  exact map_injective _ Subtype.val_injective (hind h')

noncomputable def mvPolynomialEquivPolynomialChart (A : Subalgebra k K) {n : ℕ} {w : Fin n → L} (hind : AlgebraicIndependent K w) :
    MvPolynomial (Fin n) A ≃+* polynomialChart A w :=
  RingEquiv.ofBijective ((eval₂Hom (CubeVariety.inclusionToExtension (K' := L) A) w).codRestrict (polynomialChart A w) (eval₂_mem_polynomialChart A w))
    ⟨fun P Q h => eval₂Hom_injective_of_algebraicIndependent A hind (congrArg Subtype.val h), fun y => by
      obtain ⟨P, hP⟩ := exists_eval₂_eq_of_mem_polynomialChart A w y.2
      exact ⟨P, Subtype.ext hP⟩⟩

theorem fg_polynomialChart {A : Subalgebra k K} (hA : A.FG) {n : ℕ} (w : Fin n → L) : (polynomialChart A w).FG := by
  classical
  have h : polynomialChart A w = mapToExtensionField (K' := L) A ⊔ Algebra.adjoin k (Set.range w) := by
    rw [polynomialChart, Algebra.adjoin_union, Algebra.adjoin_eq]
  rw [h]
  exact (hA.map _).sup ⟨(Set.finite_range w).toFinset, by simp⟩

theorem exists_mem_polynomialChart_div_eq {A : Subalgebra k K} (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) {n : ℕ}
    {w : Fin n → L} (hadj : IntermediateField.adjoin K (Set.range w) = ⊤) :
    ∀ x : L, ∃ a ∈ polynomialChart A w, ∃ b ∈ polynomialChart A w, b ≠ 0 ∧ x = a / b := by
  set B := polynomialChart A w
  let F₀ : Subfield L :=
    { carrier := {x | ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b}
      zero_mem' := ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp⟩
      one_mem' := ⟨1, B.one_mem, 1, B.one_mem, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
          mul_ne_zero hb0 hd0, div_add_div a c hb0 hd0⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, mul_ne_zero hb0 hd0,
          div_mul_div_comm a b c d⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        exact ⟨-a, B.neg_mem ha, b, hb, hb0, (neg_div b a).symm⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [ha0]⟩
        · exact ⟨b, hb, a, ha, ha0, inv_div a b⟩ }
  let E : IntermediateField K L := F₀.toIntermediateField (fun z => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA z
    exact ⟨algebraMap K L a, Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField ha)), algebraMap K L b,
      Algebra.subset_adjoin (Or.inl (CubeVariety.algebraMap_mem_mapToExtensionField hb)), (_root_.map_ne_zero _).2 hb0, map_div₀ _ _ _⟩)
  have hw : Set.range w ⊆ E := by
    rintro _ ⟨i, rfl⟩
    exact ⟨w i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩), 1, B.one_mem, one_ne_zero, (div_one _).symm⟩
  have hle : IntermediateField.adjoin K (Set.range w) ≤ E := (IntermediateField.adjoin_le_iff).2 hw
  rw [hadj] at hle
  intro x
  exact hle IntermediateField.mem_top

theorem isNormalAffineChart_polynomialChart {A : Subalgebra k K} (hA : IsNormalAffineChart A) {n : ℕ} {w : Fin n → L}
    (hind : AlgebraicIndependent K w) (hadj : IntermediateField.adjoin K (Set.range w) = ⊤) :
    IsNormalAffineChart (polynomialChart A w) := by
  have hfr := exists_mem_polynomialChart_div_eq hA.2.1 hadj
  refine ⟨fg_polynomialChart hA.1 w, hfr, ?_⟩
  have : IsIntegrallyClosed A := CubeVariety.isIntegrallyClosed_of_isNormalAffineChart hA
  have hmv : ∀ e : ℕ, IsIntegrallyClosed (MvPolynomial (Fin e) A) := by
    intro e
    induction e with
    | zero =>
      exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toRingEquiv
    | succ e ih =>
      exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A e).symm.toRingEquiv
  have : IsIntegrallyClosed (MvPolynomial (Fin n) A) := hmv n
  have : IsIntegrallyClosed (polynomialChart A w) := IsIntegrallyClosed.of_equiv (mvPolynomialEquivPolynomialChart A hind)
  have : IsFractionRing (polynomialChart A w) L := CubeVariety.isFractionRing_of_exists_eq_div hfr
  intro x hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  exact y.2
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
