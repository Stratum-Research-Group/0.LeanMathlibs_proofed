import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizedIdealMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
universe u

open IsLocalRing

theorem exists_notMem_isRegularLocalRing_quotient_spanImage {C : Type u} [CommRing C] [IsNoetherianRing C]
    (hO : ∀ I : Ideal C, IsOpen {P : PrimeSpectrum (C ⧸ I) | IsRegularLocalRing (Localization.AtPrime P.asIdeal)})
    {r : ℕ} (z : Fin r → C) (P : Ideal C) [hP : P.IsPrime] (hzP : ∀ i, z i ∈ P)
    (L : Type u) [CommRing L] [Algebra C L] [IsLocalization.AtPrime L P]
    (hL : ∀ T : Finset (Fin r), IsRegularLocalRing (L ⧸ (spanImage z T).map (algebraMap C L)) ∧
      ∀ j ∉ T, ¬ MemLocalizedIdeal P (spanImage z T) (z j)) :
    ∃ t ∉ P, ∀ Q : Ideal C, Q.IsPrime → t ∉ Q → ∀ T : Finset (Fin r), (∀ i ∈ T, z i ∈ Q) →
      (∀ (Qb : Ideal (C ⧸ spanImage z T)) [Qb.IsPrime], Qb.comap (Ideal.Quotient.mk (spanImage z T)) = Q →
        IsRegularLocalRing (Localization.AtPrime Qb)) ∧
      ∀ T' ⊆ T, (∀ a b : C, MemLocalizedIdeal Q (spanImage z T') (a * b) → MemLocalizedIdeal Q (spanImage z T') a ∨ MemLocalizedIdeal Q (spanImage z T') b) ∧
        ∀ j ∉ T', ¬ MemLocalizedIdeal Q (spanImage z T') (z j) := by
  classical
  have hdomP : ∀ T : Finset (Fin r), ∀ a b : C,
      MemLocalizedIdeal P (spanImage z T) (a * b) → MemLocalizedIdeal P (spanImage z T) a ∨ MemLocalizedIdeal P (spanImage z T) b := by
    intro T
    have hle : spanImage z T ≤ P := spanImage_le z T P (fun i _ => hzP i)
    haveI := (hL T).1
    exact (isDomain_quotient_map_iff (L := L) P (spanImage z T) hle).1 inferInstance
  choose f hfP hf using fun T => exists_notMem_forall_memLocalizedIdeal_iff (spanImage z T) P (hdomP T)
  let U : Finset (Fin r) → Set (PrimeSpectrum C) := fun T =>
    (PrimeSpectrum.comap (Ideal.Quotient.mk (spanImage z T)) ''
      {Qb | ¬ IsRegularLocalRing (Localization.AtPrime Qb.asIdeal)})ᶜ
  have hUo : ∀ T, IsOpen (U T) := fun T =>
    ((PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _
      Ideal.Quotient.mk_surjective).isClosedMap _ (hO _).isClosed_compl).isOpen_compl
  have hPU : ∀ T, (⟨P, hP⟩ : PrimeSpectrum C) ∈ U T := by
    rintro T ⟨Qb, hQb, e⟩
    apply hQb
    have e' : Qb.asIdeal.comap (Ideal.Quotient.mk (spanImage z T)) = P :=
      congrArg PrimeSpectrum.asIdeal e
    exact (isRegularLocalRing_quotient_map_iff_localization (L := L) P (spanImage z T) Qb.asIdeal e').1 (hL T).1
  have hWo : IsOpen (⋂ T ∈ (Finset.univ : Finset (Finset (Fin r))), U T) :=
    isOpen_biInter_finset (fun T _ => hUo T)
  obtain ⟨V, ⟨t, rfl⟩, hPV, hVW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_iInter₂.2 fun T _ => hPU T) hWo
  refine ⟨t * ∏ T : Finset (Fin r), f T, ?_, ?_⟩
  · intro h
    rcases hP.mem_or_mem h with h | h
    · exact (PrimeSpectrum.mem_basicOpen _ _).1 hPV h
    · obtain ⟨T, -, h⟩ := (hP.prod_mem_iff).1 h
      exact hfP T h
  · intro Q hQ htQ T hT
    have htQ' : t ∉ Q := fun h => htQ (Q.mul_mem_right _ h)
    have hfQ : ∀ T, f T ∉ Q := fun T h => by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ T)
      exact htQ (Q.mul_mem_left _ (hc ▸ Q.mul_mem_right c h))
    have hQW : (⟨Q, hQ⟩ : PrimeSpectrum C) ∈ U T :=
      Set.mem_iInter₂.1 (hVW ((PrimeSpectrum.mem_basicOpen _ _).2 htQ')) T (Finset.mem_univ _)
    refine ⟨fun Qb hQb e => ?_, fun T' hT' => ?_⟩
    · by_contra hn
      exact hQW ⟨⟨Qb, hQb⟩, hn, PrimeSpectrum.ext e⟩
    · have hle : spanImage z T' ≤ Q := spanImage_le z T' Q (fun i hi => hT i (hT' hi))
      have hs := hf T' Q hQ hle (hfQ T')
      refine ⟨fun a b h => ?_, fun j hj h => (hL T').2 j hj ((hs _).1 h)⟩
      rcases hdomP T' a b ((hs _).1 h) with h1 | h1
      · exact Or.inl ((hs _).2 h1)
      · exact Or.inr ((hs _).2 h1)

theorem exists_maximalIdeal_localization_eq_span_union {C L : Type u} [CommRing C] [CommRing L] [Algebra C L] [IsNoetherianRing C] (Q : Ideal C)
    [Q.IsPrime] [IsLocalization.AtPrime L Q] [IsLocalRing L] {r : ℕ} (z : Fin r → C) (T : Finset (Fin r))
    (hT : ∀ i ∈ T, z i ∈ Q) (hreg : IsRegularLocalRing (L ⧸ (spanImage z T).map (algebraMap C L)))
    (hch : ∀ T' ⊆ T, (∀ a b : C, MemLocalizedIdeal Q (spanImage z T') (a * b) → MemLocalizedIdeal Q (spanImage z T') a ∨ MemLocalizedIdeal Q (spanImage z T') b) ∧
        ∀ j ∉ T', ¬ MemLocalizedIdeal Q (spanImage z T') (z j)) :
    ∃ (c : ℕ) (y : Fin c → L), maximalIdeal L =
        Ideal.span ((algebraMap C L ∘ z) '' (T : Set (Fin r)) ∪ Set.range y) ∧
      ringKrullDim L = ((T.card + c : ℕ) : WithBot ℕ∞) := by
  haveI : IsNoetherianRing L := IsLocalization.isNoetherianRing Q.primeCompl L inferInstance
  have hz : ∀ i ∈ T, (algebraMap C L ∘ z) i ∈ maximalIdeal L := fun i hi =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q (z i)).2 (hT i hi)
  have hd := ringKrullDim_quotient_spanImage_add_card (algebraMap C L ∘ z) T hz
    (fun T' h => by
      rw [spanImage_comp]
      exact (isDomain_quotient_map_iff (L := L) Q (spanImage z T') (spanImage_le z T' Q (fun i hi => hT i (h hi)))).2 (hch T' h).1)
    (fun T' h j _ hj' => by
      rw [spanImage_comp]
      intro h0
      rw [Ideal.Quotient.eq_zero_iff_mem] at h0
      exact (hch T' h).2 j hj' ((algebraMap_mem_map_iff_memLocalizedIdeal (L := L) Q _ _).1 h0))
  rw [spanImage_comp] at hd
  exact exists_maximalIdeal_eq_span_union_of_ringKrullDim_add_card (algebraMap C L ∘ z) T hz (by rw [spanImage_comp]; exact hreg) (by rw [spanImage_comp]; exact hd)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
