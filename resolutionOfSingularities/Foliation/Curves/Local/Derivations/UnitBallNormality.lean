import Foliation.Curves.Local.Derivations.IntegerSubalgebra

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def unitBallValuationSubring (M : IntermediateField k Ω) : ValuationSubring M where
  carrier := {a : M | ‖(a : Ω)‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, IntermediateField.coe_mul, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, IntermediateField.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' a := by
    by_cases h : ‖(a : Ω)‖ ≤ 1
    · exact Or.inl h
    · right
      push Not at h
      show ‖((a⁻¹ : M) : Ω)‖ ≤ 1
      rw [IntermediateField.coe_inv, norm_inv]
      exact inv_le_one_of_one_le₀ h.le

def integerSubalgebra_ringEquiv_unitBallValuationSubring (M : IntermediateField k Ω) (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) :
    integerSubalgebra M hk ≃+* unitBallValuationSubring M where
  toFun a := ⟨⟨a.1, a.2.1⟩, a.2.2⟩
  invFun b := ⟨b.1.1, ⟨b.1.2, b.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem isIntegrallyClosed_integerSubalgebra (M : IntermediateField k Ω)
    (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) : IsIntegrallyClosed (integerSubalgebra M hk) :=
  IsIntegrallyClosed.of_equiv (integerSubalgebra_ringEquiv_unitBallValuationSubring M hk).symm

theorem isIntegrallyClosed_mvPolynomial (R : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) R) := by
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv
  | succ n ih =>
    have := ih
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv

theorem algebraicIndependent_of_coe_subset {B : Subalgebra k Ω} {L : IntermediateField k Ω} (hBL : (B : Set Ω) ⊆ L)
    {q : ℕ} {u : Fin q → Ω} (hu : AlgebraicIndependent L u) : AlgebraicIndependent B u := by
  let ι : B →+* L :=
    { toFun := fun b => ⟨b, hBL b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hι : Function.Injective ι := fun a b h => Subtype.ext (congrArg Subtype.val h :)
  intro P Q hPQ
  have key : ∀ P : MvPolynomial (Fin q) B,
      MvPolynomial.aeval u (MvPolynomial.map ι P) = MvPolynomial.aeval u P := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  apply MvPolynomial.map_injective ι hι
  apply hu
  rw [key, key]
  exact hPQ

theorem exists_finset_mem_adjoin_union_range {T : Set Ω} {q : ℕ} {u : Fin q → Ω} {a : Ω}
    (ha : a ∈ Algebra.adjoin k (T ∪ Set.range u)) :
    ∃ S : Finset Ω, (S : Set Ω) ⊆ T ∧ a ∈ Algebra.adjoin k ((S : Set Ω) ∪ Set.range u) := by
  classical
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨{x}, by simpa using hx, Algebra.subset_adjoin (Or.inl (by simp))⟩
    · exact ⟨∅, by simp, Algebra.subset_adjoin (Or.inr hx)⟩
  | algebraMap r => exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨S1, h1, hx⟩ := hx
    obtain ⟨S2, h2, hy⟩ := hy
    refine ⟨S1 ∪ S2, by simp [h1, h2], add_mem ?_ ?_⟩
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (by simp)) hx
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (by simp)) hy
  | mul x y _ _ hx hy =>
    obtain ⟨S1, h1, hx⟩ := hx
    obtain ⟨S2, h2, hy⟩ := hy
    refine ⟨S1 ∪ S2, by simp [h1, h2], mul_mem ?_ ?_⟩
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (by simp)) hx
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (by simp)) hy

theorem aeval_mem_adjoin_union_range (B : Subalgebra k Ω) {q : ℕ} (u : Fin q → Ω)
    (P : MvPolynomial (Fin q) B) :
    MvPolynomial.aeval u P ∈ Algebra.adjoin k ((B : Set Ω) ∪ Set.range u) := by
  induction P using MvPolynomial.induction_on with
  | C b =>
    rw [MvPolynomial.aeval_C]
    exact Algebra.subset_adjoin (Or.inl b.2)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem exists_aeval_eq_of_mem_adjoin_union_range (B : Subalgebra k Ω) {q : ℕ} (u : Fin q → Ω) {s : Ω}
    (hs : s ∈ Algebra.adjoin k ((B : Set Ω) ∪ Set.range u)) :
    ∃ P : MvPolynomial (Fin q) B, MvPolynomial.aeval u P = s := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C ⟨x, hx⟩, by rw [MvPolynomial.aeval_C]; rfl⟩
    · exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
  | algebraMap r =>
    exact ⟨MvPolynomial.C (algebraMap k B r), by rw [MvPolynomial.aeval_C]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P * Q, map_mul _ _ _⟩

theorem isIntegrallyClosed_adjoin_union_algebraicIndependent {B : Subalgebra k Ω} [IsIntegrallyClosed B] {q : ℕ}
    {u : Fin q → Ω} (hu : AlgebraicIndependent B u) :
    IsIntegrallyClosed (Algebra.adjoin k ((B : Set Ω) ∪ Set.range u)) := by
  let S := Algebra.adjoin k ((B : Set Ω) ∪ Set.range u)
  let φ : MvPolynomial (Fin q) B →+* S :=
    { toFun := fun P => ⟨MvPolynomial.aeval u P, aeval_mem_adjoin_union_range B u P⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun P Q => Subtype.ext (map_mul _ P Q)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P Q => Subtype.ext (map_add _ P Q) }
  have hbij : Function.Bijective φ := by
    constructor
    · intro P Q h
      exact hu (congrArg Subtype.val h :)
    · rintro ⟨s, hs⟩
      obtain ⟨P, hP⟩ := exists_aeval_eq_of_mem_adjoin_union_range B u hs
      exact ⟨P, Subtype.ext hP⟩
  have := isIntegrallyClosed_mvPolynomial B q
  exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective φ hbij)

end Foliation.Curves.Local.Derivations
