import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpanImageKrullDim
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
universe u

open IsLocalRing

theorem exists_maximalIdeal_eq_span_union_of_ringKrullDim_add_card {L : Type u} [CommRing L] [IsLocalRing L] [IsNoetherianRing L] {r : ℕ} (z : Fin r → L)
    (T : Finset (Fin r)) (hz : ∀ i ∈ T, z i ∈ maximalIdeal L)
    (hreg : IsRegularLocalRing (L ⧸ spanImage z T)) (hd : ringKrullDim (L ⧸ spanImage z T) + T.card = ringKrullDim L) :
    ∃ (c : ℕ) (y : Fin c → L), maximalIdeal L = Ideal.span (z '' (T : Set (Fin r)) ∪ Set.range y) ∧
      ringKrullDim L = ((T.card + c : ℕ) : WithBot ℕ∞) := by
  classical
  have hfg : (maximalIdeal (L ⧸ spanImage z T)).FG := IsNoetherian.noetherian _
  obtain ⟨S, hSe, hSsp⟩ := Submodule.FG.exists_span_set_encard_eq_spanFinrank hfg
  have hSf : S.Finite := Set.finite_of_encard_eq_coe hSe
  set F := hSf.toFinset with hF
  have hFS : (F : Set (L ⧸ spanImage z T)) = S := hSf.coe_toFinset
  have hn : F.card = (maximalIdeal (L ⧸ spanImage z T)).spanFinrank := by
    have := Set.encard_coe_eq_coe_finsetCard F
    rw [hFS, hSe] at this; exact_mod_cast this.symm
  let f : Fin F.card → L ⧸ spanImage z T := fun j => (F.equivFin.symm j : L ⧸ spanImage z T)
  have hfF : ∀ j, f j ∈ F := fun j => (F.equivFin.symm j).2
  let y : Fin F.card → L := fun j => Function.surjInv Ideal.Quotient.mk_surjective (f j)
  have hy : ∀ j, Ideal.Quotient.mk (spanImage z T) (y j) = f j := fun j => Function.surjInv_eq _ _
  have hSm : ∀ q ∈ S, q ∈ maximalIdeal (L ⧸ spanImage z T) := fun q hq => hSsp ▸ Submodule.subset_span hq
  have hym : ∀ j, y j ∈ maximalIdeal L := by
    intro j
    by_contra h
    have hu : IsUnit (y j) := by
      rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at h; exact h
    have hu' := hu.map (Ideal.Quotient.mk (spanImage z T))
    rw [hy] at hu'
    exact (mem_maximalIdeal _).1 (hSm _ (hFS ▸ hfF j)) hu'
  set J := Ideal.span (z '' (T : Set (Fin r)) ∪ Set.range y) with hJ
  have hJm : J ≤ maximalIdeal L := by
    rw [hJ, Ideal.span_le]
    rintro _ (⟨i, hi, rfl⟩ | ⟨j, rfl⟩)
    · exact hz i hi
    · exact hym j
  have hker : spanImage z T ≤ J := by rw [spanImage_eq]; exact Ideal.span_mono Set.subset_union_left
  have hmapJ : maximalIdeal (L ⧸ spanImage z T) ≤ J.map (Ideal.Quotient.mk (spanImage z T)) := by
    rw [← hSsp, ← hFS]
    show Submodule.span _ _ ≤ _
    rw [Submodule.span_le]
    intro q hq
    have e : q = f (F.equivFin ⟨q, hq⟩) := by simp [f]
    rw [e, ← hy]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨_, rfl⟩))
  have hmax : maximalIdeal L ≤ J := by
    intro a ha
    have h1 : Ideal.Quotient.mk (spanImage z T) a ∈ J.map (Ideal.Quotient.mk _) := by
      apply hmapJ
      haveI := isLocalRing_quotient_of_le_maximalIdeal (spanImage z T) (spanImage_le z T _ hz)
      rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.maximalIdeal_quotient_eq_map]; exact Ideal.mem_map_of_mem _ ha
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
    obtain ⟨b, hb, e⟩ := h1
    have h2 : a - b ∈ spanImage z T := Ideal.Quotient.eq.1 e.symm
    have := J.add_mem (hker h2) hb
    simpa using this
  refine ⟨F.card, y, le_antisymm hmax hJm, ?_⟩
  have hQd := hreg.spanFinrank_maximalIdeal
  rw [← hd, ← hQd, ← hn]
  push_cast
  abel

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
