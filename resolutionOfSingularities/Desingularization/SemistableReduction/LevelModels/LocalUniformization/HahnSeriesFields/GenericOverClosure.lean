import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicMatroidClosureField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.RelativeIndependence

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe v
variable {k : Type*} {κ : Type v} [Field k] [Field κ] [Algebra k κ] {B B' : Set κ}
  {ι ι' ι'' : Type*}

variable (k) in
def IsGenericOver (B : Set κ) (a : ι → κ) : Prop := AlgebraicIndependent (IntermediateField.adjoin k B) a

lemma isGenericOver_intermediateField_iff (L : IntermediateField k κ) (a : ι → κ) :
    IsGenericOver k (L : Set κ) a ↔ AlgebraicIndependent L a := by
  rw [IsGenericOver, IntermediateField.adjoin_self]

lemma adjoin_subset_closure (B : Set κ) :
    (IntermediateField.adjoin k B : Set κ) ⊆ (AlgebraicIndependent.matroid k κ).closure B := by
  rw [← coe_matroidClosureField]
  refine (IntermediateField.adjoin_le_iff (T := matroidClosureField k B)).2 ?_
  rw [coe_matroidClosureField]
  exact subset_closure_of_subset rfl subset_rfl

lemma sup_adjoin_subset_closure (L : IntermediateField k κ) (T : Set κ) :
    ((L ⊔ IntermediateField.adjoin k T : IntermediateField k κ) : Set κ) ⊆
      (AlgebraicIndependent.matroid k κ).closure (L ∪ T) := by
  refine subset_trans ?_ (adjoin_subset_closure _)
  rw [IntermediateField.adjoin_union, IntermediateField.adjoin_self]

lemma closure_matroid_intermediateField (L : IntermediateField k κ) (s : Set κ) :
    (AlgebraicIndependent.matroid L κ).closure s =
      (AlgebraicIndependent.matroid k κ).closure (L ∪ s) := by
  have := closure_eq_closure_union_range_algebraMap (K := k) (L := L) (P := κ) s
  rwa [show range (algebraMap L κ) = (L : Set κ) from Subtype.range_coe] at this

lemma eRk_union_intermediateField (L : IntermediateField k κ) (s : Set κ) :
    (AlgebraicIndependent.matroid k κ).eRk (L ∪ s) =
      (AlgebraicIndependent.matroid k κ).eRk L + (AlgebraicIndependent.matroid L κ).eRk s :=
  eRk_union_eq_add_of_closure_eq_closure_union _ _ rfl rfl _ (closure_matroid_intermediateField L) s

lemma isRkFinite_matroid_intermediateField_iff {L : IntermediateField k κ} (hL : (AlgebraicIndependent.matroid k κ).IsRkFinite L)
    {s : Set κ} :
    (AlgebraicIndependent.matroid L κ).IsRkFinite s ↔
      (AlgebraicIndependent.matroid k κ).IsRkFinite s := by
  have h := eRk_union_intermediateField L s
  constructor
  · intro hs
    have : (AlgebraicIndependent.matroid k κ).IsRkFinite (L ∪ s) := by
      rw [← Matroid.eRk_ne_top_iff, h]
      exact WithTop.add_ne_top.2 ⟨hL.eRk_lt_top.ne, hs.eRk_lt_top.ne⟩
    exact this.subset subset_union_right
  · intro hs
    have := (hL.union hs).eRk_lt_top.ne
    rw [h] at this
    exact Matroid.eRk_ne_top_iff.1 (WithTop.add_ne_top.1 this).2

lemma natRank_matroid_intermediateField {L : IntermediateField k κ} (hL : (AlgebraicIndependent.matroid k κ).IsRkFinite L)
    {s : Set κ} (hs : (AlgebraicIndependent.matroid k κ).IsRkFinite s) :
    natRank (AlgebraicIndependent.matroid L κ) s = relativeRank (AlgebraicIndependent.matroid k κ) s L := by
  have h := eRk_union_intermediateField L s
  rw [← cast_natRank hL, ← cast_natRank (hL.union hs), ← cast_natRank ((isRkFinite_matroid_intermediateField_iff hL).2 hs)] at h
  have h' : natRank (AlgebraicIndependent.matroid k κ) (L ∪ s) =
      natRank (AlgebraicIndependent.matroid k κ) L + natRank (AlgebraicIndependent.matroid L κ) s := by
    exact_mod_cast h
  rw [relativeRank, union_comm, h']; omega

lemma relativeRank_matroid_intermediateField {L : IntermediateField k κ} (hL : (AlgebraicIndependent.matroid k κ).IsRkFinite L)
    {s t : Set κ} (hs : (AlgebraicIndependent.matroid k κ).IsRkFinite s)
    (ht : (AlgebraicIndependent.matroid k κ).IsRkFinite t) :
    relativeRank (AlgebraicIndependent.matroid L κ) s t = relativeRank (AlgebraicIndependent.matroid k κ) s (L ∪ t) := by
  rw [relativeRank, natRank_matroid_intermediateField hL (hs.union ht), natRank_matroid_intermediateField hL ht, relativeRank_union_eq_add hs ht hL]; omega

lemma isRkFinite_range [Finite ι] (a : ι → κ) : (AlgebraicIndependent.matroid k κ).IsRkFinite (range a) :=
  (AlgebraicIndependent.matroid k κ).isRkFinite_of_finite (finite_range a)

lemma natRank_range_le_card [Fintype ι] (a : ι → κ) :
    natRank (AlgebraicIndependent.matroid k κ) (range a) ≤ Fintype.card ι := by
  have h : (AlgebraicIndependent.matroid k κ).eRk (range a) ≤ Fintype.card ι := by
    refine ((AlgebraicIndependent.matroid k κ).eRk_le_encard _).trans ?_
    rw [← image_univ]
    exact (encard_image_le _ _).trans (by simp)
  rw [← cast_natRank (isRkFinite_range a)] at h
  exact_mod_cast h

lemma relativeRank_range_le_card [Fintype ι] (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) (a : ι → κ) :
    relativeRank (AlgebraicIndependent.matroid k κ) (range a) B ≤ Fintype.card ι :=
  (relativeRank_le_natRank (isRkFinite_range a) hB).trans (natRank_range_le_card a)

lemma algebraicIndependent_iff_natRank_eq_card [Fintype ι] (a : ι → κ) :
    AlgebraicIndependent k a ↔ natRank (AlgebraicIndependent.matroid k κ) (range a) = Fintype.card ι := by
  constructor
  · intro h
    have hi : (AlgebraicIndependent.matroid k κ).Indep (range a) :=
      AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range
    rw [natRank, hi.eRk_eq_encard, ← image_univ, h.injective.encard_image]
    simp
  · intro h
    have h1 : (AlgebraicIndependent.matroid k κ).eRk (range a) = Fintype.card ι := by
      rw [← cast_natRank (isRkFinite_range a), h]
    have h2 : (range a).encard ≤ Fintype.card ι := by
      rw [← image_univ]
      exact (encard_image_le _ _).trans (by simp)
    have h3 := (AlgebraicIndependent.matroid k κ).eRk_le_encard (range a)
    have hi : (AlgebraicIndependent.matroid k κ).Indep (range a) :=
      (Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range a)).2 (le_antisymm h3 (h1 ▸ h2))
    have inj : Function.Injective a := by
      rw [← injOn_univ]
      refine finite_univ.injOn_of_encard_image_eq ?_
      rw [image_univ]
      refine le_antisymm (by simpa using h2) ?_
      rw [h1] at h3; simpa using h3
    exact (algebraicIndependent_subtype_range inj).1 (AlgebraicIndependent.matroid_indep_iff.1 hi)

lemma isGenericOver_iff_relativeRank_eq_card [Fintype ι] (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) (a : ι → κ) :
    IsGenericOver k B a ↔ relativeRank (AlgebraicIndependent.matroid k κ) (range a) B = Fintype.card ι := by
  have hL := isRkFinite_of_subset_closure hB (adjoin_subset_closure (k := k) B)
  rw [IsGenericOver, algebraicIndependent_iff_natRank_eq_card, natRank_matroid_intermediateField hL (isRkFinite_range a)]
  have h1 : relativeRank (AlgebraicIndependent.matroid k κ) (range a) B ≤
      relativeRank (AlgebraicIndependent.matroid k κ) (range a) (IntermediateField.adjoin k B) :=
    relativeRank_le_of_subset_closure (isRkFinite_range a) hB (adjoin_subset_closure B) (subset_closure_of_subset rfl subset_union_left)
  have h2 := relativeRank_anti_right rfl (isRkFinite_range (k := k) a) hL (IntermediateField.subset_adjoin k B)
  rw [le_antisymm h1 h2]

lemma IsGenericOver.of_subset_closure [Finite ι] {a : ι → κ} (h : IsGenericOver k B a)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hB' : B' ⊆ (AlgebraicIndependent.matroid k κ).closure B) : IsGenericOver k B' a := by
  have := Fintype.ofFinite ι
  have f := isRkFinite_of_subset_closure hB hB'
  rw [isGenericOver_iff_relativeRank_eq_card hB] at h
  rw [isGenericOver_iff_relativeRank_eq_card f]
  exact le_antisymm (relativeRank_range_le_card f a)
    (h ▸ relativeRank_le_of_subset_closure (isRkFinite_range a) hB hB' (subset_closure_of_subset rfl subset_union_left))

lemma IsGenericOver.of_union_range_of_card_eq_add [Fintype ι] [Fintype ι'] [Fintype ι''] {a : ι → κ} {b : ι' → κ} {c : ι'' → κ}
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) (ha : IsGenericOver k B a)
    (hb : IsGenericOver k (B ∪ range a) b)
    (hc : range c = range a ∪ range b)
    (hn : Fintype.card ι'' = Fintype.card ι + Fintype.card ι') : IsGenericOver k B c := by
  rw [isGenericOver_iff_relativeRank_eq_card hB] at ha ⊢
  rw [isGenericOver_iff_relativeRank_eq_card (hB.union (isRkFinite_range a))] at hb
  rw [hc, union_comm, relativeRank_union_eq_add (isRkFinite_range b) (isRkFinite_range a) hB, ha, hb, hn, add_comm]

lemma IsGenericOver.union_range_of_card_eq_add [Fintype ι] [Fintype ι'] [Fintype ι''] {a : ι → κ} {b : ι' → κ} {c : ι'' → κ}
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) (h : IsGenericOver k B c)
    (hc : range c ⊆ (AlgebraicIndependent.matroid k κ).closure (range b ∪ range a ∪ B))
    (hn : Fintype.card ι'' = Fintype.card ι + Fintype.card ι') :
    IsGenericOver k B a ∧ IsGenericOver k (B ∪ range a) b := by
  rw [isGenericOver_iff_relativeRank_eq_card hB] at h ⊢
  rw [isGenericOver_iff_relativeRank_eq_card (hB.union (isRkFinite_range a))]
  have h1 := relativeRank_le_of_subset_closure ((isRkFinite_range b).union (isRkFinite_range a)) hB (subset_closure_of_subset rfl subset_rfl) hc
  rw [relativeRank_union_eq_add (isRkFinite_range b) (isRkFinite_range a) hB] at h1
  have h2 := relativeRank_range_le_card hB a
  have h3 := relativeRank_range_le_card (hB.union (isRkFinite_range a)) b
  omega

lemma IsGenericOver.swap [Finite ι] [Finite ι'] {a : ι → κ} {b : ι' → κ}
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) (ha : IsGenericOver k B a)
    (hb : IsGenericOver k (B ∪ range a) b) :
    IsGenericOver k B b ∧ IsGenericOver k (B ∪ range b) a := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  refine (ha.of_union_range_of_card_eq_add hB hb (c := Sum.elim a b) (Sum.elim_range _ _) (by simp)).union_range_of_card_eq_add hB
    (subset_closure_of_subset rfl ?_) (by simp [add_comm])
  rw [Sum.elim_range]; exact subset_union_left

lemma IsGenericOver.range_subset_closure_of_range_subset [Fintype ι] {a b : ι → κ} (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (h : IsGenericOver k B a)
    (hc : range a ⊆ (AlgebraicIndependent.matroid k κ).closure (range b ∪ B)) :
    range b ⊆ (AlgebraicIndependent.matroid k κ).closure (B ∪ range a) := by
  rw [isGenericOver_iff_relativeRank_eq_card hB] at h
  have h1 : relativeRank (AlgebraicIndependent.matroid k κ) (range b ∪ range a) B ≤
      relativeRank (AlgebraicIndependent.matroid k κ) (range b) B :=
    relativeRank_le_of_subset_closure (isRkFinite_range b) hB (subset_closure_of_subset rfl subset_rfl)
      (union_subset (subset_closure_of_subset rfl subset_union_left) hc)
  rw [relativeRank_union_eq_add (isRkFinite_range b) (isRkFinite_range a) hB] at h1
  have h2 := relativeRank_range_le_card hB b
  rw [← relativeRank_eq_zero_iff rfl (isRkFinite_range b) (hB.union (isRkFinite_range a))]
  omega

lemma IsGenericOver.map [Finite ι] {a : ι → κ} (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (h : IsGenericOver k B a) (τ : κ ≃ₐ[k] κ) :
    IsGenericOver k (τ '' B) fun i => τ (a i) := by
  have := Fintype.ofFinite ι
  have e : ∀ s, (AlgebraicIndependent.matroid k κ).eRk (τ '' s) =
      (AlgebraicIndependent.matroid k κ).eRk s := eRk_image_of_injective τ.toAlgHom τ.injective
  have f : (AlgebraicIndependent.matroid k κ).IsRkFinite (τ '' B) := by
    rw [← Matroid.eRk_ne_top_iff, e]; exact hB.eRk_lt_top.ne
  rw [isGenericOver_iff_relativeRank_eq_card hB] at h
  rw [isGenericOver_iff_relativeRank_eq_card f, ← h, show (range fun i => τ (a i)) = τ '' range a from range_comp τ a]
  simp only [relativeRank, natRank, ← image_union, e]

lemma exists_isGenericOver_fin (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) (r : ℕ) :
    ∃ a : Fin r → κ, IsGenericOver k B a := by
  induction r with
  | zero => exact ⟨Fin.elim0, by rw [isGenericOver_iff_relativeRank_eq_card hB]; simp [relativeRank]⟩
  | succ r ih =>
    obtain ⟨a, ha⟩ := ih
    have f := hB.union (isRkFinite_range a)
    obtain ⟨t, ht⟩ : ∃ t, t ∉ (AlgebraicIndependent.matroid k κ).closure (B ∪ range a) := by
      by_contra h
      push Not at h
      exact hinf (isRkFinite_of_subset_closure f fun x _ => h x)
    have hb : IsGenericOver k (B ∪ range a) fun _ : Unit => t := by
      rw [isGenericOver_iff_relativeRank_eq_card f]
      have h1 := relativeRank_range_le_card f fun _ : Unit => t
      have h2 := (relativeRank_eq_zero_iff rfl (isRkFinite_range fun _ : Unit => t) f).not.2
        fun h => ht (h ⟨(), rfl⟩)
      simp only [Fintype.card_unique] at h1 ⊢
      omega
    refine ⟨Fin.cons t a, ha.of_union_range_of_card_eq_add hB hb ?_ (by simp)⟩
    rw [Fin.range_cons, range_const, union_singleton]

lemma exists_isGenericOver [Finite ι] (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) :
    ∃ a : ι → κ, IsGenericOver k B a := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨a, ha⟩ := exists_isGenericOver_fin hinf hB r
  exact ⟨a ∘ e, AlgebraicIndependent.comp ha e e.injective⟩

lemma IsGenericOver.exists_algEquiv_fixing_eq [IsAlgClosed κ] {ι : Type} [Finite ι] {a a' : ι → κ} (h : IsGenericOver k B a)
    (h' : IsGenericOver k B a') : ∃ τ : κ ≃ₐ[k] κ, (∀ c ∈ B, τ c = c) ∧ ∀ i, τ (a i) = a' i := by
  obtain ⟨τ, hτ⟩ := exists_algEquiv_comp_eq_of_injective (K := IntermediateField.adjoin k B)
    (R := MvPolynomial ι (IntermediateField.adjoin k B))
    (by rw [MvPolynomial.trdeg_of_isDomain]; simpa using Cardinal.lt_aleph0_of_finite ι)
    (MvPolynomial.aeval a) (MvPolynomial.aeval a') h h'
  refine ⟨τ.restrictScalars k, fun c hc => τ.commutes ⟨c, IntermediateField.subset_adjoin k B hc⟩,
    fun i => by simpa using hτ (MvPolynomial.X i)⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup
