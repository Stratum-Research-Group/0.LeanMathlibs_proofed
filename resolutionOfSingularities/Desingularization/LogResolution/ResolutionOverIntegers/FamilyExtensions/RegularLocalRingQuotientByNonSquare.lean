import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.RegularLocalQuotient

open IsLocalRing

variable {R : Type*} [CommRing R]

theorem maximalIdeal_quotient_eq_map [IsLocalRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)] :
    maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) := by
  have h : ((maximalIdeal (R ⧸ I)).comap (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  rw [← IsLocalRing.eq_maximalIdeal h, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

theorem spanFinrank_maximalIdeal_quotient_add_one_le [IsLocalRing R] [IsNoetherianRing R] {f : R}
    (hf : f ∈ maximalIdeal R) (hf2 : f ∉ (maximalIdeal R) ^ 2) [IsLocalRing (R ⧸ Ideal.span {f})] :
    (maximalIdeal (R ⧸ Ideal.span {f})).spanFinrank + 1 ≤ (maximalIdeal R).spanFinrank := by
  classical
  set m := maximalIdeal R
  set k := ResidueField R
  set V := CotangentSpace R
  set d := Module.finrank k V with hd
  have hdm : m.spanFinrank = d := spanFinrank_maximalIdeal_eq_finrank_cotangentSpace R
  set v : V := m.toCotangent ⟨f, hf⟩
  have hv : v ≠ 0 := by
    intro h; exact hf2 ((Ideal.toCotangent_eq_zero _ _).mp h)
  set K := k ∙ v
  have hK : Module.finrank k K = 1 := finrank_span_singleton hv
  have hq : Module.finrank k (V ⧸ K) + 1 = d := by
    rw [← hK]; exact Submodule.finrank_quotient_add_finrank K
  set e := Module.finrank k (V ⧸ K)
  let bas := Module.finBasisOfFinrankEq k (V ⧸ K) (rfl : Module.finrank k (V ⧸ K) = e)
  have hsurj : Function.Surjective (fun y : m => K.mkQ (m.toCotangent y)) :=
    (Submodule.mkQ_surjective K).comp (Ideal.toCotangent_surjective m)
  choose c hc using fun j : Fin e => hsurj (bas j)
  set s : Set m := insert ⟨f, hf⟩ (Set.range c)
  have hspan : Submodule.span k (m.toCotangent '' s) = ⊤ := by
    set W := Submodule.span k (m.toCotangent '' s)
    have hKW : K ≤ W := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨⟨f, hf⟩, Set.mem_insert _ _, rfl⟩
    have hmap : W.map K.mkQ = ⊤ := by
      rw [eq_top_iff, ← bas.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨m.toCotangent (c j), Submodule.subset_span ⟨c j, Set.mem_insert_of_mem _ ⟨j, rfl⟩, rfl⟩, ?_⟩
      exact hc j
    have := Submodule.comap_map_mkQ K W
    rw [hmap, Submodule.comap_top, sup_eq_right.mpr hKW] at this
    exact this.symm
  rw [CotangentSpace.span_image_eq_top_iff] at hspan
  have hm : m = Ideal.span ((↑) '' s) := by
    have := congrArg (Submodule.map m.subtype) hspan
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at this
    exact this.symm
  rw [hdm, maximalIdeal_quotient_eq_map, ← hq]
  rw [show maximalIdeal R = m from rfl, hm, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f), Ideal.span_insert_zero,
    ← Set.range_comp, ← Set.range_comp, ← Set.image_univ]
  have h1 : (Ideal.span ((Ideal.Quotient.mk (Ideal.span {f}) ∘ (↑) ∘ c) '' (Set.univ : Set (Fin e)))).spanFinrank ≤
      ((Ideal.Quotient.mk (Ideal.span {f}) ∘ (↑) ∘ c) '' (Set.univ : Set (Fin e))).ncard :=
    Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_univ.image _)
  have h2 : ((Ideal.Quotient.mk (Ideal.span {f}) ∘ (↑) ∘ c) '' (Set.univ : Set (Fin e))).ncard ≤ e := by
    calc _ ≤ (Set.univ : Set (Fin e)).ncard := Set.ncard_image_le Set.finite_univ
      _ = e := by simp [Set.ncard_univ]
  omega

theorem isRegularLocalRing_quotient_of_not_mem_sq [IsRegularLocalRing R] {f : R}
    (hf : f ∈ maximalIdeal R) (hf2 : f ∉ (maximalIdeal R) ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {f}) := by
  have hne : Ideal.span {f} ≠ ⊤ := by
    intro h
    have : Ideal.span {f} ≤ maximalIdeal R := by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hf
    rw [h, top_le_iff] at this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top this
  have : Nontrivial (R ⧸ Ideal.span {f}) := Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (R ⧸ Ideal.span {f}) := .of_surjective' _ Ideal.Quotient.mk_surjective
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have h1 := spanFinrank_maximalIdeal_quotient_add_one_le hf hf2
  have h2 : ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {f}) + 1 := by
    have := ringKrullDim_le_ringKrullDim_quotient_add_encard {f} (by
      rw [Set.singleton_subset_iff, Ring.jacobson_eq_sInf_isMaximal]
      refine (Submodule.mem_sInf).mpr fun I hI => ?_
      rw [IsLocalRing.eq_maximalIdeal hI]; exact hf)
    simpa using this
  have h3 : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  rw [← h3] at h2
  set a := (maximalIdeal (R ⧸ Ideal.span {f})).spanFinrank
  set b := (maximalIdeal R).spanFinrank
  obtain ⟨c, hc⟩ : ∃ c, b = a + 1 + c := ⟨b - (a + 1), by omega⟩
  rw [hc] at h2
  have h4 : ((a + 1 + c : ℕ) : WithBot ℕ∞) = (a : WithBot ℕ∞) + ((c : WithBot ℕ∞) + 1) := by
    push_cast; ring
  rw [h4] at h2
  have h5 : (a : WithBot ℕ∞) + ((c : WithBot ℕ∞) + 1) ≤ ringKrullDim (R ⧸ Ideal.span {f}) + 1 := h2
  generalize ringKrullDim (R ⧸ Ideal.span {f}) = D at h5 ⊢
  induction D using WithBot.recBotCoe with
  | bot => simp at h5
  | coe D =>
    induction D using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      have : ((a + (c + 1) : ℕ) : WithBot ℕ∞) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
        push_cast; exact h5
      have := WithBot.coe_le_coe.mp this
      have := ENat.natCast_le_natCast.mp this
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))

end Desingularization.LogResolution.ExistenceOfResolution.RegularLocalQuotient
