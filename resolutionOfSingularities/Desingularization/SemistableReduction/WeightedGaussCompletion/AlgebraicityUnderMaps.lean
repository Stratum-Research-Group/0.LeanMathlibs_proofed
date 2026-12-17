import Desingularization.SemistableReduction.WeightedGaussCompletion.ResiduePolynomial
import Mathlib
universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

open Set AlgebraicIndependent

theorem isAlgebraic_map_of_injective {B C T U : Type*} [CommRing B] [CommRing C] [CommRing T] [CommRing U]
    [Algebra B T] [Algebra C U] (φ : T →+* U) (g : B →+* C) (hg : Function.Injective g)
    (h : (algebraMap C U).comp g = φ.comp (algebraMap B T)) {a : T} (ha : IsAlgebraic B a) :
    IsAlgebraic C (φ a) := by
  obtain ⟨p, hp, hpa⟩ := ha
  refine ⟨p.map g, (Polynomial.map_ne_zero_iff hg).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, h, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, hpa, map_zero]

theorem map_mem_adjoin_image_of_mem_adjoin {κ L R : Type u} [Field κ] [Field L] [Algebra κ L] [Field R]
    (f : L →+* R) (k₁ : IntermediateField κ L) (k' : Subfield R) (hk : ∀ c ∈ k₁, f c ∈ k')
    (S : Set L) : ∀ b ∈ Algebra.adjoin k₁ S, f b ∈ Algebra.adjoin k' (f '' S) := by
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem y hy => exact Algebra.subset_adjoin (mem_image_of_mem f hy)
  | algebraMap r =>
    have : f (algebraMap k₁ L r) = algebraMap k' R ⟨f r, hk r r.2⟩ := rfl
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

theorem isAlgebraic_map_adjoin_image {κ L R : Type u} [Field κ] [Field L] [Algebra κ L] [Field R]
    (f : L →+* R) (k₁ : IntermediateField κ L) (k' : Subfield R) (hk : ∀ c ∈ k₁, f c ∈ k')
    (S : Set L) {a : L} (ha : IsAlgebraic (Algebra.adjoin k₁ S) a) :
    IsAlgebraic (Algebra.adjoin k' (f '' S)) (f a) := by
  let g : Algebra.adjoin k₁ S →+* Algebra.adjoin k' (f '' S) :=
    (f.comp (algebraMap (Algebra.adjoin k₁ S) L)).codRestrict _
      (fun b => map_mem_adjoin_image_of_mem_adjoin f k₁ k' hk S b.1 b.2)
  refine isAlgebraic_map_of_injective f g ?_ (RingHom.ext fun _ => rfl) ha
  intro b c hbc
  exact Subtype.ext (f.injective (congrArg Subtype.val hbc))

theorem isAlgebraic_of_algebraicIndependent_image {κ L R : Type u} [Field κ] [Field L] [Algebra κ L] [Field R] (f : L →+* R)
    (k₁ : IntermediateField κ L) (k' : Subfield R) (hk : ∀ c ∈ k₁, f c ∈ k') {m i : ℕ}
    (x : Fin m → L) (w : L) (ybar : Fin i → R)
    (hU : ∀ z : Fin (i + 1) → L, (∀ l, z l ∈ Set.range x ∪ {w}) → ¬ AlgebraicIndependent k₁ z)
    (hV : AlgebraicIndependent k' ybar) (hVmem : ∀ l, ybar l ∈ Algebra.adjoin k' (Set.range (f ∘ x))) :
    IsAlgebraic (IntermediateField.adjoin k₁ (Set.range x)) w := by
  obtain ⟨S, hS⟩ := (matroid k₁ L).exists_isBasis (range x)
  obtain ⟨hSind, hSsub, hSalg⟩ := matroid_isBasis_iff.mp hS
  let N := matroid k' R
  have hT : range (f ∘ x) ⊆ N.closure (f '' S) := by
    rintro _ ⟨a, rfl⟩
    rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact isAlgebraic_map_adjoin_image f k₁ k' hk S (hSalg _ (mem_range_self a))
  have hcl : N.closure (range (f ∘ x)) ⊆ N.closure (f '' S) :=
    N.closure_subset_closure_of_subset_closure hT
  have hY : range ybar ⊆ N.closure (range (f ∘ x)) := by
    rintro _ ⟨l, rfl⟩
    rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact isAlgebraic_algebraMap (⟨ybar l, hVmem l⟩ : Algebra.adjoin k' (range (f ∘ x)))
  have hInd : N.Indep (range ybar) := by
    rw [matroid_indep_iff]; exact hV.to_subtype_range
  have h1 := hInd.encard_le_eRk_of_subset (hY.trans hcl)
  rw [N.eRk_closure_eq] at h1
  have h2 := h1.trans ((N.eRk_le_encard (f '' S)).trans (encard_image_le f S))
  rw [hV.injective.encard_range] at h2
  have hSfin : S.Finite := (finite_range x).subset hSsub
  have : Finite S := hSfin.to_subtype
  rw [← hSfin.cast_ncard_eq] at h2
  have hcard : i ≤ Nat.card S := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h2
    rw [Nat.card_coe_set_eq]; exact_mod_cast h2
  let e : Fin i ↪ S := (Fin.castLEEmb hcard).trans (Finite.equivFin S).symm.toEmbedding
  let y : Fin i → L := fun j => ((e j : S) : L)
  have hy : AlgebraicIndependent k₁ y := hSind.comp e e.injective
  have hyx : ∀ j, y j ∈ range x := fun j => hSsub (e j).2
  by_contra hw
  have htr : Transcendental (Algebra.adjoin k₁ (range y)) w := by
    intro halg
    refine hw (isAlgebraic_map_of_injective (RingHom.id L)
      ((algebraMap (Algebra.adjoin k₁ (range y)) L).codRestrict
        (IntermediateField.adjoin k₁ (range x)) (fun b => ?_)) ?_ (RingHom.ext fun _ => rfl) halg)
    · have hb : (b : L) ∈ Algebra.adjoin k₁ (range x) :=
        Algebra.adjoin_mono (range_subset_iff.2 hyx) b.2
      exact IntermediateField.algebra_adjoin_le_adjoin k₁ (range x) hb
    · intro b c hbc
      exact Subtype.ext (show (b : L) = c from
        congrArg (fun t : IntermediateField.adjoin k₁ (range x) => (t : L)) hbc)
  have hind := (hy.option_iff_transcendental w).mpr htr
  refine hU ((fun o : Option (Fin i) => o.elim w y) ∘ finSuccEquiv i) ?_
    (hind.comp _ (finSuccEquiv i).injective)
  intro l
  simp only [Function.comp_apply]
  cases finSuccEquiv i l with
  | none => exact Or.inr rfl
  | some j => exact Or.inl (hyx j)

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
