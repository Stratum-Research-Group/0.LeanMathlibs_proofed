import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LeafSubstitution
open IntermediateField Desingularization.SemistableReduction.UniversalPolydiscs

section
variable {M : Type u} [Field M]

lemma isSeparable_of_subset {A B : Type*} [Field A] [Field B] [Algebra A M] [Algebra B M]
    (E1 : IntermediateField A M) (E2 : IntermediateField B M) (h : ∀ x, x ∈ E1 → x ∈ E2) {x : M}
    (hx : IsSeparable E1 x) : IsSeparable E2 x := by
  let θ : E1 →+* E2 :=
    { toFun := fun z => ⟨z.1, h _ z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hq : ((minpoly E1 x).map θ).Separable := Polynomial.Separable.map hx
  refine Polynomial.Separable.of_dvd hq (minpoly.dvd E2 x ?_)
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap E2 M).comp θ = algebraMap E1 M := RingHom.ext fun _ => rfl
  rw [this, ← Polynomial.aeval_def, minpoly.aeval]

variable {k : Type u} [Field k] [Algebra k M]

lemma isSeparatingTranscendenceBasisOver_comp_equiv {ι ι' : Type} (B : IntermediateField k M) {z : ι → M} (e : ι' ≃ ι)
    (h : IsSeparatingTranscendenceBasisOver B z) : IsSeparatingTranscendenceBasisOver B (z ∘ ⇑e) := by
  refine ⟨h.1.comp _ e.injective, fun g => ?_⟩
  have hr : Set.range (z ∘ ⇑e) = Set.range z := e.surjective.range_comp z
  rw [hr]
  exact h.2 g

lemma isSeparatingTranscendenceBasis_of_over_bot {ι : Type} {x : ι → M} (h : IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k M) x) :
    AlgebraicIndependent k x ∧ ∀ g : M, IsSeparable (adjoin k (Set.range x)) g := by
  refine ⟨h.1.restrictScalars (algebraMap k (⊥ : IntermediateField k M)).injective, fun g => ?_⟩
  refine isSeparable_of_subset _ _ (fun y hy => ?_) (h.2 g)
  have hsub : ((adjoin (⊥ : IntermediateField k M) (Set.range x) : IntermediateField _ M) : Set M) ⊆
      adjoin k (Set.range x) := by
    rw [adjoin_subset_adjoin_iff]
    refine ⟨?_, subset_adjoin _ _⟩
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    obtain ⟨c', rfl⟩ := IntermediateField.mem_bot.1 hc
    exact IntermediateField.algebraMap_mem _ c'
  exact hsub hy

open IntermediateField.algebraAdjoinAdjoin in
lemma isSeparatingTranscendenceBasisOver_of_sum_elim {ι ι' : Type} {b : ι → M} {z : ι' → M}
    (hi : AlgebraicIndependent k (Sum.elim b z))
    (hs : ∀ g : M, IsSeparable (adjoin k (Set.range (Sum.elim b z))) g) :
    IsSeparatingTranscendenceBasisOver (adjoin k (Set.range b)) z := by
  have h1 : AlgebraicIndependent k (Sum.elim z b) := by
    have := hi.comp _ (Equiv.sumComm ι' ι).injective
    convert this using 1
    ext (_ | _) <;> rfl
  have h2 := (AlgebraicIndependent.sumElim_iff.1 h1).2
  refine ⟨h2.extendScalars _, fun g => isSeparable_of_subset _ _ (fun y hy => ?_) (hs g)⟩
  rw [Set.Sum.elim_range] at hy
  rw [← adjoin_adjoin_left] at hy
  exact hy

end

section
variable {k M R : Type*} [Field k] [Field M] [Algebra k M] [CommRing R] [Algebra k R]

lemma algHom_apply_eq_of_mem_adjoin (φ₁ φ₂ : M →ₐ[k] R) (S : Set M) (h : ∀ x ∈ S, φ₁ x = φ₂ x) :
    ∀ x ∈ adjoin k S, φ₁ x = φ₂ x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx =>
    by_cases h0 : x = 0
    · simp [h0]
    · have e1 : φ₁ x * φ₁ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
      have e2 : φ₂ x * φ₂ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
      have e3 : φ₂ x⁻¹ * φ₂ x = 1 := by rw [mul_comm]; exact e2
      calc φ₁ x⁻¹ = (φ₂ x⁻¹ * φ₂ x) * φ₁ x⁻¹ := by rw [e3, one_mul]
        _ = φ₂ x⁻¹ * (φ₁ x * φ₁ x⁻¹) := by rw [hx]; ring
        _ = φ₂ x⁻¹ := by rw [e1, mul_one]

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.LeafSubstitution
