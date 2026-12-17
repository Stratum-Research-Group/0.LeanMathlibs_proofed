import Desingularization.HahnEmbedding.MoveSystem
import Desingularization.HahnEmbedding.AlgebraicMatroidClosureField
import Desingularization.HahnEmbedding.RelativeIndependence

open Set Pointwise

namespace Desingularization.AbsorbingWords
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid (algebraicMatroid)

def IsGenericOver (k : Type*) {κ J : Type*} [Field k] [Field κ] [Algebra k κ] (B : Set κ) (a : J → κ) :
    Prop := AlgebraicIndependent (IntermediateField.adjoin k B) a

section
variable {k κ J J' : Type*} [Field k] [Field κ] [Algebra k κ] {A B D : Set κ}

theorem isGenericFamilyOver_iff_isGenericOver_uncurry {N : ℕ} {α : J → Fin N → κ} :
    IsGenericFamilyOver k B α ↔ IsGenericOver k B fun x : J × Fin N => α x.1 x.2 := Iff.rfl

theorem isGenericOver_intermediateField_iff_algebraicIndependent (L : IntermediateField k κ) {a : J → κ} :
    IsGenericOver k (L : Set κ) a ↔ AlgebraicIndependent L a := by
  rw [IsGenericOver, IntermediateField.adjoin_self]

theorem algebraicMatroid_ground_eq_univ : (algebraicMatroid k κ).E = univ := rfl

theorem closure_intermediateField_eq_closure_union (L : IntermediateField k κ) (s : Set κ) :
    (algebraicMatroid L κ).closure s = (algebraicMatroid k κ).closure (L ∪ s) := by
  rw [AlgebraicClosureMatroid.closure_eq_closure_union_range_algebraMap (K := k)]
  congr 2
  exact Subtype.range_coe

theorem eRk_union_intermediateField (L : IntermediateField k κ) (s : Set κ) :
    (algebraicMatroid k κ).eRk (L ∪ s) = (algebraicMatroid k κ).eRk L + (algebraicMatroid L κ).eRk s :=
  AlgebraicClosureMatroid.eRk_union_eq_eRk_add_of_closure_eq _ _ rfl rfl _ (closure_intermediateField_eq_closure_union L) s

theorem isRkFinite_intermediateField_iff {L : IntermediateField k κ} (hL : (algebraicMatroid k κ).IsRkFinite L) {s : Set κ} :
    (algebraicMatroid L κ).IsRkFinite s ↔ (algebraicMatroid k κ).IsRkFinite s := by
  have h : (algebraicMatroid L κ).IsRkFinite s ↔ (algebraicMatroid k κ).IsRkFinite (L ∪ s) := by
    rw [← Matroid.eRk_ne_top_iff] at hL ⊢
    rw [← Matroid.eRk_ne_top_iff, eRk_union_intermediateField]
    simp [hL]
  rw [h, isRkFinite_union_iff]
  exact ⟨fun h => h.2, fun h => ⟨hL, h⟩⟩

theorem rkNat_intermediateField_eq_relRkNat {L : IntermediateField k κ} (hL : (algebraicMatroid k κ).IsRkFinite L) {s : Set κ}
    (hs : (algebraicMatroid k κ).IsRkFinite s) : rkNat (algebraicMatroid L κ) s = relRkNat (algebraicMatroid k κ) s L := by
  have h1 := eRk_union_intermediateField L s
  rw [← cast_rkNat (hL.union hs), ← cast_rkNat hL, ← cast_rkNat ((isRkFinite_intermediateField_iff hL).2 hs), union_comm,
    ← relRkNat_add_rkNat hs hL] at h1
  have h2 : relRkNat (algebraicMatroid k κ) s L + rkNat (algebraicMatroid k κ) L = rkNat (algebraicMatroid k κ) L + rkNat (algebraicMatroid L κ) s := by
    exact_mod_cast h1
  omega

theorem adjoin_subset_algebraicMatroid_closure (B : Set κ) :
    (IntermediateField.adjoin k B : Set κ) ⊆ (algebraicMatroid k κ).closure B := by
  rw [← AlgebraicClosureMatroid.coe_closureField]
  refine IntermediateField.adjoin_le_iff.2 ?_
  rw [AlgebraicClosureMatroid.coe_closureField]
  exact (algebraicMatroid k κ).subset_closure _

theorem algebraicMatroid_closure_adjoin (B : Set κ) :
    (algebraicMatroid k κ).closure (IntermediateField.adjoin k B) = (algebraicMatroid k κ).closure B :=
  subset_antisymm (Matroid.closure_subset_closure_of_subset_closure (adjoin_subset_algebraicMatroid_closure B))
    (Matroid.closure_subset_closure _ (IntermediateField.subset_adjoin k B))

theorem sup_adjoin_subset_closure_union (L : IntermediateField k κ) (B : Set κ) :
    ((L ⊔ IntermediateField.adjoin k B : IntermediateField k κ) : Set κ) ⊆
      (algebraicMatroid k κ).closure (L ∪ B) := by
  rw [← AlgebraicClosureMatroid.coe_closureField]
  have : L ⊔ IntermediateField.adjoin k B ≤ AlgebraicClosureMatroid.closureField k (L ∪ B) := by
    refine sup_le (fun x hx => ?_) (IntermediateField.adjoin_le_iff.2 fun x hx => ?_)
    · rw [← SetLike.mem_coe, AlgebraicClosureMatroid.coe_closureField]
      exact (algebraicMatroid k κ).subset_closure _ (subset_univ _) (Or.inl hx)
    · rw [AlgebraicClosureMatroid.coe_closureField]
      exact (algebraicMatroid k κ).subset_closure _ (subset_univ _) (Or.inr hx)
  exact this

theorem isRkFinite_range [Finite J] (M : Matroid κ) (a : J → κ) : M.IsRkFinite (range a) :=
  Matroid.isRkFinite_of_finite _ (finite_range a)

theorem rkNat_range_le_card [Fintype J] (M : Matroid κ) (a : J → κ) :
    rkNat M (range a) ≤ Fintype.card J := by
  have h1 := M.eRk_le_encard (range a)
  have h2 : (range a).encard ≤ Fintype.card J := by
    rw [← image_univ]
    exact (encard_image_le _ _).trans (by simp)
  rw [← cast_rkNat (isRkFinite_range M a)] at h1
  exact_mod_cast h1.trans h2

theorem relRkNat_range_le_card [Fintype J] {M : Matroid κ} (hB : M.IsRkFinite B) (a : J → κ) :
    relRkNat M (range a) B ≤ Fintype.card J :=
  (relRkNat_le_rkNat (isRkFinite_range M a) hB).trans (rkNat_range_le_card M a)

theorem algebraicIndependent_iff_rkNat_range_eq_card [Fintype J] {a : J → κ} :
    AlgebraicIndependent k a ↔ rkNat (algebraicMatroid k κ) (range a) = Fintype.card J := by
  have hc : Function.Injective a → (range a).encard = Fintype.card J := fun h => by
    rw [← image_univ, h.encard_image]; simp
  constructor
  · intro h
    have h1 : (algebraicMatroid k κ).Indep (range a) := h.to_subtype_range
    have h2 := h1.eRk_eq_encard
    rw [hc h.injective, ← cast_rkNat (isRkFinite_range _ a)] at h2
    exact_mod_cast h2
  · intro h
    have h1 := cast_rkNat (isRkFinite_range (algebraicMatroid k κ) a)
    rw [h] at h1
    have h2 : (range a).encard ≤ Fintype.card J := by
      rw [← image_univ]
      exact (encard_image_le _ _).trans (by simp)
    have h3 : (range a).encard = Fintype.card J :=
      le_antisymm h2 (h1 ▸ (algebraicMatroid k κ).eRk_le_encard _)
    have h4 : (algebraicMatroid k κ).Indep (range a) :=
      (Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range a)).2 (by rw [h3, h1])
    have h5 : Function.Injective a := by
      rw [← injOn_univ]
      refine finite_univ.injOn_of_encard_image_eq ?_
      rw [image_univ, h3]; simp
    exact (algebraicIndependent_subtype_range h5).1 h4

theorem isGenericOver_iff_relRkNat_eq_card [Fintype J] (hB : (algebraicMatroid k κ).IsRkFinite B) {a : J → κ} :
    IsGenericOver k B a ↔ relRkNat (algebraicMatroid k κ) (range a) B = Fintype.card J := by
  rw [IsGenericOver, algebraicIndependent_iff_rkNat_range_eq_card, rkNat_intermediateField_eq_relRkNat (isRkFinite_of_subset_closure hB (adjoin_subset_algebraicMatroid_closure B)) (isRkFinite_range _ a),
    ← relRkNat_closure_right, algebraicMatroid_closure_adjoin, relRkNat_closure_right]

theorem isGenericOver_iff_card_le_relRkNat [Fintype J] (hB : (algebraicMatroid k κ).IsRkFinite B) {a : J → κ} :
    IsGenericOver k B a ↔ Fintype.card J ≤ relRkNat (algebraicMatroid k κ) (range a) B := by
  rw [isGenericOver_iff_relRkNat_eq_card hB]
  have := relRkNat_range_le_card hB a
  omega

theorem IsGenericOver.of_subset_closure [Finite J] {a : J → κ} (h : IsGenericOver k B a) (hB : (algebraicMatroid k κ).IsRkFinite B)
    (hA : A ⊆ (algebraicMatroid k κ).closure B) : IsGenericOver k A a := by
  have := Fintype.ofFinite J
  rw [isGenericOver_iff_card_le_relRkNat hB] at h
  rw [isGenericOver_iff_card_le_relRkNat (isRkFinite_of_subset_closure hB hA)]
  exact h.trans (relRkNat_le_relRkNat_of_subset_closure (isRkFinite_range _ a) hB hA (subset_closure_of_subset rfl subset_union_left))

theorem IsGenericOver.mono [Finite J] {a : J → κ} (h : IsGenericOver k B a) (hB : (algebraicMatroid k κ).IsRkFinite B)
    (hA : A ⊆ B) : IsGenericOver k A a := h.of_subset_closure hB (subset_closure_of_subset rfl hA)

theorem IsGenericOver.closure [Finite J] {a : J → κ} (h : IsGenericOver k B a) (hB : (algebraicMatroid k κ).IsRkFinite B) :
    IsGenericOver k ((algebraicMatroid k κ).closure B) a := h.of_subset_closure hB subset_rfl

theorem IsGenericOver.comp {a : J → κ} (h : IsGenericOver k B a) (f : J' → J) (hf : Function.Injective f) :
    IsGenericOver k B (a ∘ f) := AlgebraicIndependent.comp h f hf

theorem isGenericOver_sumElim_iff [Finite J] [Finite J'] (hB : (algebraicMatroid k κ).IsRkFinite B) {a : J → κ}
    {b : J' → κ} : IsGenericOver k B (Sum.elim a b) ↔ IsGenericOver k B a ∧ IsGenericOver k (B ∪ range a) b := by
  have := Fintype.ofFinite J
  have := Fintype.ofFinite J'
  have hBa := hB.union (isRkFinite_range _ a)
  rw [isGenericOver_iff_relRkNat_eq_card hB, isGenericOver_iff_relRkNat_eq_card hB, isGenericOver_iff_relRkNat_eq_card hBa, Sum.elim_range, union_comm (range a),
    relRkNat_union_eq_add (isRkFinite_range _ b) (isRkFinite_range _ a) hB, Fintype.card_sum]
  have := relRkNat_range_le_card hB a
  have := relRkNat_range_le_card hBa b
  omega

theorem IsGenericOver.sumElim_swap {a : J → κ} {b : J' → κ} (h : IsGenericOver k B (Sum.elim a b)) :
    IsGenericOver k B (Sum.elim b a) := by
  have := h.comp Sum.swap (Function.LeftInverse.injective Sum.swap_swap)
  convert this using 1
  ext (x | x) <;> rfl

theorem IsGenericOver.exchange [Finite J] [Finite J'] (hB : (algebraicMatroid k κ).IsRkFinite B) {a : J → κ} {b : J' → κ}
    (ha : IsGenericOver k B a) (hb : IsGenericOver k (B ∪ range a) b) : IsGenericOver k (B ∪ range b) a :=
  ((isGenericOver_sumElim_iff hB).1 ((isGenericOver_sumElim_iff hB).2 ⟨ha, hb⟩).sumElim_swap).2

theorem IsGenericOver.union_of_indepOver [Finite J] {a : J → κ} (h : IsGenericOver k A a) (hA : (algebraicMatroid k κ).IsRkFinite A)
    (hB : (algebraicMatroid k κ).IsRkFinite B) (hi : IndepOver (algebraicMatroid k κ) (range a) A B) : IsGenericOver k (A ∪ B) a := by
  have := Fintype.ofFinite J
  rw [isGenericOver_iff_relRkNat_eq_card (hA.union hB), (indepOver_iff_relRkNat_union_eq (isRkFinite_range _ a) hA hB).1 hi, ← isGenericOver_iff_relRkNat_eq_card hA]
  exact h

theorem isRkFinite_image_algEquiv (σ : κ ≃ₐ[k] κ) (hB : (algebraicMatroid k κ).IsRkFinite B) :
    (algebraicMatroid k κ).IsRkFinite (σ '' B) := by
  rw [← Matroid.eRk_lt_top_iff] at hB ⊢
  exact (AlgebraicClosureMatroid.eRk_image_of_injective σ.toAlgHom σ.injective B).trans_lt hB

theorem rkNat_image_algEquiv (σ : κ ≃ₐ[k] κ) (B : Set κ) : rkNat (algebraicMatroid k κ) (σ '' B) = rkNat (algebraicMatroid k κ) B :=
  congrArg ENat.toNat (AlgebraicClosureMatroid.eRk_image_of_injective σ.toAlgHom σ.injective B)

theorem relRkNat_image_algEquiv (σ : κ ≃ₐ[k] κ) (A B : Set κ) :
    relRkNat (algebraicMatroid k κ) (σ '' A) (σ '' B) = relRkNat (algebraicMatroid k κ) A B := by
  rw [relRkNat, ← image_union, rkNat_image_algEquiv, rkNat_image_algEquiv, relRkNat]

theorem IsGenericOver.image [Finite J] {a : J → κ} (h : IsGenericOver k B a) (hB : (algebraicMatroid k κ).IsRkFinite B)
    (σ : κ ≃ₐ[k] κ) : IsGenericOver k (σ '' B) fun j => σ (a j) := by
  have := Fintype.ofFinite J
  rw [isGenericOver_iff_relRkNat_eq_card hB] at h
  rw [isGenericOver_iff_relRkNat_eq_card (isRkFinite_image_algEquiv σ hB), ← h, ← relRkNat_image_algEquiv σ (range a), ← range_comp]
  rfl

theorem IsGenericOver.map_algEquiv_of_fixes [Finite J] {a : J → κ} (h : IsGenericOver k B a) (hB : (algebraicMatroid k κ).IsRkFinite B)
    (σ : κ ≃ₐ[k] κ) (hσ : ∀ c ∈ B, σ c = c) : IsGenericOver k B fun j => σ (a j) := by
  have := h.image hB σ
  rwa [image_congr hσ, image_id'] at this

theorem exists_isGenericOver_of_not_isRkFinite (hinf : ¬ (algebraicMatroid k κ).IsRkFinite univ) (hB : (algebraicMatroid k κ).IsRkFinite B)
    (J : Type*) [Finite J] : ∃ a : J → κ, IsGenericOver k B a := by
  have fL := isRkFinite_of_subset_closure hB (adjoin_subset_algebraicMatroid_closure B)
  obtain ⟨s, hs⟩ := (algebraicMatroid (IntermediateField.adjoin k B) κ).exists_isBase
  have hi : s.Infinite := fun hf => hinf ((isRkFinite_intermediateField_iff fL).1 (by
    have := (Matroid.isRkFinite_of_finite (algebraicMatroid (IntermediateField.adjoin k B) κ) hf).closure
    rwa [hs.closure_eq] at this))
  have := hi.to_subtype
  obtain ⟨f⟩ : Nonempty (J ↪ s) := by
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin J
    exact ⟨(e.toEmbedding.trans Fin.valEmbedding).trans (Infinite.natEmbedding s)⟩
  have h1 : AlgebraicIndependent (IntermediateField.adjoin k B) ((↑) : s → κ) := hs.indep
  exact ⟨_, h1.comp f f.injective⟩

theorem exists_isGenericFamilyOver_of_not_isRkFinite (hinf : ¬ (algebraicMatroid k κ).IsRkFinite univ) (hB : (algebraicMatroid k κ).IsRkFinite B)
    (J : Type*) [Finite J] (N : ℕ) : ∃ a : J → Fin N → κ, IsGenericFamilyOver k B a :=
  let ⟨a, h⟩ := exists_isGenericOver_of_not_isRkFinite hinf hB (J × Fin N)
  ⟨fun i j => a (i, j), h⟩

theorem IsGenericOver.exists_algEquiv_eq_on_closure_apply_eq [IsAlgClosed κ] [Finite J] {a b : J → κ} (hB : (algebraicMatroid k κ).IsRkFinite B)
    (ha : IsGenericOver k B a) (hb : IsGenericOver k B b) :
    ∃ τ : κ ≃ₐ[k] κ, (∀ c ∈ (algebraicMatroid k κ).closure B, τ c = c) ∧ ∀ j, τ (a j) = b j := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  have h1 := (ha.closure hB).comp e.symm e.symm.injective
  have h2 := (hb.closure hB).comp e.symm e.symm.injective
  rw [← AlgebraicClosureMatroid.coe_closureField, isGenericOver_intermediateField_iff_algebraicIndependent] at h1 h2
  obtain ⟨τ, hτ⟩ := AlgebraicClosureMatroid.exists_algEquiv_comp_eq (K := AlgebraicClosureMatroid.closureField k B)
    (R := MvPolynomial (Fin m) (AlgebraicClosureMatroid.closureField k B)) (by simp) _ _ h1 h2
  refine ⟨τ.restrictScalars k, fun c hc => ?_, fun j => ?_⟩
  · rw [← AlgebraicClosureMatroid.coe_closureField] at hc
    exact τ.commutes ⟨c, hc⟩
  · simpa using hτ (MvPolynomial.X (e j))

end

end Desingularization.AbsorbingWords
