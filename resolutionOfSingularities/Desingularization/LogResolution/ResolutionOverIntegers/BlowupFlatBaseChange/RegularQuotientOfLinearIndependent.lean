import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular
open IsLocalRing

theorem natCast_le_of_add_le_add_right (e s : ℕ) (D : WithBot ℕ∞) (h : ((s + e : ℕ) : WithBot ℕ∞) ≤ D + (s : WithBot ℕ∞)) :
    ((e : ℕ) : WithBot ℕ∞) ≤ D := by
  induction D using WithBot.recBotCoe with
  | bot => simp at h
  | coe D =>
    induction D using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      have h' : ((s + e : ℕ) : WithBot ℕ∞) ≤ ((n + s : ℕ) : WithBot ℕ∞) := by
        simpa [← WithBot.coe_add, ← ENat.natCast_add] using h
      have : s + e ≤ n + s := by exact_mod_cast h'
      exact_mod_cast (show e ≤ n by omega)

theorem exists_isRegularLocalRing_quotient_span_of_linearIndependent {B : Type*} [CommRing B] [IsRegularLocalRing B] {σ : Type*} [Fintype σ]
    (r : σ → B) (hr : ∀ j, r j ∈ maximalIdeal B)
    (hli : LinearIndependent (ResidueField B) (fun j => (maximalIdeal B).toCotangent ⟨r j, hr j⟩)) :
    ∃ _ : IsLocalRing (B ⧸ Ideal.span (Set.range r)),
      IsRegularLocalRing (B ⧸ Ideal.span (Set.range r)) := by
  classical
  set I := Ideal.span (Set.range r) with hI
  have hIm : I ≤ maximalIdeal B := by
    rw [hI, Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hr j
  have hIt : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (h ▸ hIm))
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIt
  have hloc : IsLocalRing (B ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  refine ⟨hloc, ?_⟩
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  let κ := ResidueField B
  let V := CotangentSpace B
  let v : σ → V := fun j => (maximalIdeal B).toCotangent ⟨r j, hr j⟩
  let K : Submodule κ V := Submodule.span κ (Set.range v)
  let e := Module.finrank κ (V ⧸ K)
  let bW := Module.finBasis κ (V ⧸ K)
  have hsurj : Function.Surjective (maximalIdeal B).toCotangent := Ideal.toCotangent_surjective _
  choose w hw using fun i : Fin e => K.mkQ_surjective (bW i)
  have hex : ∀ i : Fin e, ∃ x : B, ∃ hx : x ∈ maximalIdeal B,
      (maximalIdeal B).toCotangent ⟨x, hx⟩ = w i := fun i => by
    obtain ⟨y, hy⟩ := hsurj (w i); exact ⟨y, y.2, hy⟩
  choose g hgm hg using hex
  have hK : Module.finrank κ K = Fintype.card σ := finrank_span_eq_card hli
  have hV : Module.finrank κ V = Fintype.card σ + e := by
    rw [← hK, add_comm]; exact (Submodule.finrank_quotient_add_finrank K).symm
  have hspan : Ideal.span (Set.range r ∪ Set.range (fun i : Fin e => g i))
      = maximalIdeal B := by
    let s : Set (maximalIdeal B) := Set.range (fun j => (⟨r j, hr j⟩ : maximalIdeal B)) ∪
      Set.range (fun i => (⟨g i, hgm i⟩ : maximalIdeal B))
    have h1 : Submodule.span κ ((maximalIdeal B).toCotangent '' s) = ⊤ := by
      set S' := Submodule.span κ ((maximalIdeal B).toCotangent '' s)
      have hKS : K ≤ S' := by
        apply Submodule.span_mono
        rintro _ ⟨j, rfl⟩; exact ⟨⟨r j, hr j⟩, Or.inl ⟨j, rfl⟩, rfl⟩
      have hmap : S'.map K.mkQ = ⊤ := by
        rw [eq_top_iff, ← bW.span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨w i, Submodule.subset_span ⟨⟨g i, hgm i⟩, Or.inr ⟨i, rfl⟩, hg i⟩, hw i⟩
      have := Submodule.comap_map_mkQ K S'
      rw [hmap, Submodule.comap_top, sup_eq_right.mpr hKS] at this
      exact this.symm
    rw [CotangentSpace.span_image_eq_top_iff] at h1
    have h2 := congrArg (Submodule.map (maximalIdeal B).subtype) h1
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h2
    refine Eq.trans ?_ h2
    congr 1
    ext x
    simp only [s, Set.mem_union, Set.mem_range, Set.mem_image]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨⟨r j, hr j⟩, Or.inl ⟨j, rfl⟩, rfl⟩
      · exact ⟨⟨g i, hgm i⟩, Or.inr ⟨i, rfl⟩, rfl⟩
    · rintro ⟨y, (⟨j, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  have hmC : maximalIdeal (B ⧸ I) =
      Ideal.span (Set.range (fun i : Fin e => Ideal.Quotient.mk I (g i))) := by
    have hm1 : maximalIdeal (B ⧸ I) = (maximalIdeal B).map (Ideal.Quotient.mk I) := by
      rw [← IsLocalRing.maximalIdeal_comap (Ideal.Quotient.mk I),
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    rw [hm1, ← hspan, Ideal.map_span, Set.image_union, Ideal.span_union]
    have h0 : Ideal.span (Ideal.Quotient.mk I '' Set.range r) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    rw [h0, bot_sup_eq, ← Set.range_comp]
    rfl
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hle : (maximalIdeal (B ⧸ I)).spanFinrank ≤ e := by
    rw [hmC]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])
  refine le_trans (by exact_mod_cast hle) (natCast_le_of_add_le_add_right e (Fintype.card σ) _ ?_)
  have hd : ((Fintype.card σ + e : ℕ) : WithBot ℕ∞) = ringKrullDim B := by
    rw [← hV, ← IsRegularLocalRing.spanFinrank_maximalIdeal, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  rw [hd]
  have hj : ((Finset.univ.image r : Finset B) : Set B) ⊆ Ring.jacobson B := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    intro x hx
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
    obtain ⟨j, rfl⟩ := hx; exact hr j
  have := ringKrullDim_le_ringKrullDim_quotient_add_card (Finset.univ.image r) hj
  rw [show ((Finset.univ.image r : Finset B) : Set B) = Set.range r by simp] at this
  refine this.trans ?_
  gcongr
  exact_mod_cast (Finset.card_image_le.trans (by simp))

end Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular
