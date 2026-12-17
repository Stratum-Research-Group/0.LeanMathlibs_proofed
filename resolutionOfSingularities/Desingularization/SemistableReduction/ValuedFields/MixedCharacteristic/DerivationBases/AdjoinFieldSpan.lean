import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.GoodBasis
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
  {L : IntermediateField k Ω} {n : ℕ} {τ τ₁ : Fin n → Ω} {p : ℕ}

theorem coord_add (x x' : (Fin n → Fin p) → L) : xCoord τ₁ (x + x') = xCoord τ₁ x + xCoord τ₁ x' := by
  unfold xCoord
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by simp [add_mul]

theorem coord_single (a : Fin n → Fin p) (c : L) : xCoord τ₁ (Pi.single a c) = (c : Ω) * monomial τ₁ a := by
  unfold xCoord
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem le_adjoinField : L ≤ sumNorm L τ₁ := le_sup_left

theorem root_mem_adjoinField (i : Fin n) : τ₁ i ∈ sumNorm L τ₁ :=
  (le_sup_right : IntermediateField.adjoin k (Set.range τ₁) ≤ sumNorm L τ₁)
    (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)

theorem span_eq_adjoinField (hp : 0 < p) (hmem : ∀ i, τ i ∈ L) (hτ : ∀ i, τ₁ i ^ p = τ i) (z : Ω)
    (hz : z ∈ sumNorm L τ₁) : ∃ x : (Fin n → Fin p) → L, z = xCoord τ₁ x := by
  have halg : ∀ s ∈ Set.range τ₁, IsAlgebraic L s := by
    rintro _ ⟨i, rfl⟩
    refine (IsIntegral.of_pow hp ?_).isAlgebraic
    rw [hτ]
    exact isIntegral_algebraMap (R := L) (x := ⟨τ i, hmem i⟩)
  have h1 : z ∈ IntermediateField.adjoin L (Set.range τ₁) := by
    unfold sumNorm at hz
    rw [← IntermediateField.restrictScalars_adjoin_eq_sup] at hz
    exact hz
  have h2 : z ∈ (IntermediateField.adjoin L (Set.range τ₁)).toSubalgebra := h1
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg,
    Algebra.adjoin_range_eq_range_aeval] at h2
  obtain ⟨P, rfl⟩ := h2
  clear hz h1
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    refine ⟨Pi.single (fun i => ⟨e i % p, Nat.mod_lt _ hp⟩)
      (c * ∏ i, (⟨τ i, hmem i⟩ : L) ^ (e i / p)), ?_⟩
    rw [coord_single]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial]
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    push_cast
    rw [mul_assoc]
    congr 1
    unfold monomial
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only
    rw [← hτ, ← pow_mul, ← pow_add, Nat.div_add_mod]
  | add P Q hP hQ =>
    obtain ⟨x, hx⟩ := hP
    obtain ⟨x', hx'⟩ := hQ
    refine ⟨x + x', ?_⟩
    rw [coord_add, ← hx, ← hx', map_add]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
