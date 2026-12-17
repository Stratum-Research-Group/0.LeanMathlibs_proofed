import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeparatingTranscendenceBasis

open IntermediateField

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

theorem isAlgebraic_of_le {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {A B : IntermediateField k Ω} (hle : A ≤ B) {x : Ω} (h : IsAlgebraic A x) :
    IsAlgebraic B x := by
  let _ : Algebra A B := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower A B Ω := .of_algebraMap_eq fun _ ↦ rfl
  exact h.extendScalars (IntermediateField.inclusion hle).injective

theorem isAlgebraic_adjoin_of_injective_map {k : Type u} [Field k] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (hf : Function.Injective f) (s : Set A) {a : A}
    (h : IsAlgebraic (Algebra.adjoin k (f '' s)) (f a)) : IsAlgebraic (Algebra.adjoin k s) a := by
  rw [← AlgHom.map_adjoin] at h
  set S := Algebra.adjoin k s
  let e := Subalgebra.equivMapOfInjective S f hf
  obtain ⟨p, hp0, hp⟩ := h
  refine ⟨p.map (e.symm : S.map f →+* S), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff e.symm.injective).2 hp0
  · apply hf
    have key : ((f : A →+* B).comp ((algebraMap S A).comp (e.symm : S.map f →+* S)))
        = algebraMap (S.map f) B := by
      ext x
      have h1 : ((e (e.symm x) : S.map f) : B) = f ((e.symm x : S) : A) := rfl
      rw [e.apply_symm_apply] at h1
      simpa using h1.symm
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map]
    change (f : A →+* B) _ = 0
    rw [Polynomial.hom_eval₂, key]
    exact hp

theorem trdeg_add_one_eq_trdeg_of_isSeparable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    (L l : IntermediateField k Ω) {n : ℕ} (ut : Fin n → Ω) {W : Ω} (hW : W ∈ L)
    (hut : ∀ i, ut i ∈ L) (htr : Algebra.trdeg k l = n)
    (halg : ∀ t ∈ l, IsAlgebraic (adjoin k (Set.range ut)) t)
    (hind : AlgebraicIndependent k (fun o : Option (Fin n) => o.elim W ut))
    (hs : ∀ x ∈ L, IsSeparable (l ⊔ k⟮W⟯ : IntermediateField k Ω) x) :
    Algebra.trdeg k l + 1 = Algebra.trdeg k L := by
  classical
  set x : Option (Fin n) → Ω := fun o => o.elim W ut with hx
  set K1 : IntermediateField k Ω := adjoin k (Set.range x) with hK1
  have hxK : ∀ o, x o ∈ K1 := fun o => subset_adjoin k _ ⟨o, rfl⟩
  have hutK : adjoin k (Set.range ut) ≤ K1 :=
    adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hxK (some i))
  have hWK : W ∈ K1 := hxK none
  let M : IntermediateField K1 Ω := algebraicClosure K1 Ω
  have hF0 : (l ⊔ k⟮W⟯ : IntermediateField k Ω) ≤ M.restrictScalars k := by
    refine sup_le ?_ ?_
    · intro t ht
      show t ∈ M
      rw [mem_algebraicClosure_iff]
      exact isAlgebraic_of_le hutK (halg t ht)
    · rw [adjoin_simple_le_iff]
      show W ∈ M
      rw [mem_algebraicClosure_iff]
      have : (algebraMap K1 Ω) ⟨W, hWK⟩ = W := rfl
      rw [← this]
      exact isAlgebraic_algebraMap _
  have hz : ∀ z ∈ L, IsAlgebraic (Algebra.adjoin k (Set.range x)) z := by
    intro z hzL
    have h1 := (hs z hzL).isIntegral
    have h2 : IsAlgebraic (M.restrictScalars k) z := isAlgebraic_of_le hF0 h1.isAlgebraic
    have h3 : IsAlgebraic M z := h2
    exact isAlgebraic_algebraAdjoin_of_isAlgebraic_adjoin _ (IsAlgebraic.restrictScalars (R := K1) (S := M) h3)
  have hxL : ∀ o, x o ∈ L := fun o => by cases o with
    | none => exact hW
    | some i => exact hut i
  let y : Option (Fin n) → L := fun o => ⟨x o, hxL o⟩
  have hyx : (L.val : L → Ω) ∘ y = x := rfl
  have hyind : AlgebraicIndependent k y :=
    AlgebraicIndependent.of_comp L.val (by rw [hyx]; exact hind)
  have hb : IsTranscendenceBasis k y := by
    refine hyind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun z => ?_⟩
    apply isAlgebraic_adjoin_of_injective_map L.val Subtype.val_injective
    rw [← Set.range_comp, hyx]
    exact hz z z.2
  have := hb.lift_cardinalMk_eq_trdeg
  rw [htr]
  simp at this
  rw [← this]

end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
