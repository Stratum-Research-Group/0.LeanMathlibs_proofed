import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank

theorem span_eq_maximalIdeal_iff_span_toCotangent_eq_top {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (W : Finset B)
    (hW : ∀ x ∈ W, x ∈ maximalIdeal B) :
    Ideal.span (W : Set B) = maximalIdeal B ↔
      Submodule.span (ResidueField B)
        ((maximalIdeal B).toCotangent '' {x : maximalIdeal B | x.1 ∈ W}) = ⊤ := by
  rw [CotangentSpace.span_image_eq_top_iff]
  have hsub : (maximalIdeal B).subtype '' {x : maximalIdeal B | x.1 ∈ W} = (W : Set B) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨⟨y, hW y hy⟩, hy, rfl⟩
  constructor
  · intro h
    apply Submodule.map_injective_of_injective (maximalIdeal B).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, hsub]
    exact h
  · intro h
    have h2 := congrArg (Submodule.map (maximalIdeal B).subtype) h
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, hsub] at h2
    exact h2

theorem exists_subset_span_eq_maximalIdeal_card_eq_spanFinrank {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (U : Finset B) (hU : Ideal.span (U : Set B) = maximalIdeal B) :
    ∃ U' ⊆ U, Ideal.span (U' : Set B) = maximalIdeal B ∧
      U'.card = (maximalIdeal B).spanFinrank := by
  classical
  have hUm : ∀ x ∈ U, x ∈ maximalIdeal B := fun x hx => hU ▸ Ideal.subset_span hx
  set f := (maximalIdeal B).toCotangent
  let g : B → CotangentSpace B := fun x => if h : x ∈ maximalIdeal B then f ⟨x, h⟩ else 0
  have himg : ∀ W : Finset B, (∀ x ∈ W, x ∈ maximalIdeal B) →
      f '' {x : maximalIdeal B | x.1 ∈ W} = g '' (W : Set B) := by
    intro W hW
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, by rw [show g x.1 = f ⟨x.1, x.2⟩ from dif_pos x.2]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hW x hx⟩, hx, by rw [show g x = f ⟨x, hW x hx⟩ from dif_pos (hW x hx)]⟩
  have htop := (span_eq_maximalIdeal_iff_span_toCotangent_eq_top U hUm).mp hU
  rw [himg U hUm] at htop
  obtain ⟨b, hbt, hbspan, hbli⟩ := exists_linearIndependent (ResidueField B) (g '' (U : Set B))
  have hbfin : b.Finite := (U.finite_toSet.image g).subset hbt
  set bF := hbfin.toFinset
  have hsurj : Set.SurjOn g (U : Set B) (bF : Set (CotangentSpace B)) := by
    intro v hv
    rw [Set.Finite.coe_toFinset] at hv
    exact hbt hv
  obtain ⟨U', hU'U, hinj, hU'img⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
  have hU'sub : U' ⊆ U := fun x hx => hU'U hx
  have hU'm : ∀ x ∈ U', x ∈ maximalIdeal B := fun x hx => hUm x (hU'sub hx)
  have hgU' : g '' (U' : Set B) = b := by
    rw [← Finset.coe_image, hU'img, Set.Finite.coe_toFinset]
  have hspanb : Submodule.span (ResidueField B) b = ⊤ := by rw [hbspan, htop]
  refine ⟨U', hU'sub, ?_, ?_⟩
  · rw [span_eq_maximalIdeal_iff_span_toCotangent_eq_top U' hU'm, himg U' hU'm, hgU', hspanb]
  · have hcard1 : U'.card = bF.card := by
      rw [← hU'img, Finset.card_image_of_injOn hinj]
    have hbasis := Module.Basis.mk hbli (by rw [Subtype.range_coe, hspanb])
    let _ : Fintype b := hbfin.fintype
    have h2 : Module.finrank (ResidueField B) (CotangentSpace B) = Fintype.card b :=
      Module.finrank_eq_card_basis hbasis
    rw [hcard1, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, h2,
      Set.Finite.card_toFinset]

theorem exists_subset_span_eq_card_le_height {B : Type u} [CommRing B] [IsRegularLocalRing B] (I : Ideal B)
    (G T : Finset B) (hGI : Ideal.span (G : Set B) = I)
    (hspan : Ideal.span ((G : Set B) ∪ (T : Set B)) = maximalIdeal B)
    (hht : I.height + T.card ≤ (maximalIdeal B).spanFinrank) :
    ∃ G' ⊆ G, Ideal.span (G' : Set B) = I ∧ (G'.card : ℕ∞) ≤ I.height := by
  classical
  have hspan2 : Ideal.span (((G ∪ T : Finset B)) : Set B) = maximalIdeal B := by
    rw [Finset.coe_union]; exact hspan
  obtain ⟨U', hU', hspan', hcard⟩ := exists_subset_span_eq_maximalIdeal_card_eq_spanFinrank (G ∪ T) hspan2
  set N := (maximalIdeal B).spanFinrank with hN
  set G' := U'.filter (· ∈ G) with hG'
  set T' := U'.filter (· ∉ G) with hT'
  have hT'T : T' ⊆ T := by
    intro x hx
    rw [hT', Finset.mem_filter] at hx
    have := hU' hx.1
    rw [Finset.mem_union] at this
    exact this.resolve_left hx.2
  have hG'G : G' ⊆ G := fun x hx => (Finset.mem_filter.mp hx).2
  have hsum : G'.card + T'.card = N := by
    rw [hG', hT', Finset.card_filter_add_card_filter_not]; exact hcard
  let e : U' ≃ Fin N := U'.equivFin.trans (finCongr hcard)
  let z : Fin N → B := fun i => (e.symm i).1
  have hrange : Set.range z = (U' : Set B) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp [z]⟩
  have hz : Ideal.span (Set.range z) = maximalIdeal B := by rw [hrange]; exact hspan'
  have hdim : ringKrullDim B = N := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)).symm
  let S : Finset (Fin N) := Finset.univ.filter (fun i => z i ∈ G)
  have hzS : z '' (S : Set (Fin N)) = (G' : Set B) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
      rw [hG', Finset.coe_filter]
      exact ⟨(e.symm i).2, hi⟩
    · intro hx
      rw [hG', Finset.coe_filter] at hx
      refine ⟨e ⟨x, hx.1⟩, ?_, by simp [z]⟩
      simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      simpa [z] using hx.2
  have hprime := Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image hz hdim S
  have hheight := Desingularization.NormalCrossings.CoordinateIdeals.height_span_image_eq_card hz hdim S
  rw [hzS] at hprime hheight
  have hzinj : Function.Injective z := fun i j h => e.symm.injective (Subtype.ext h)
  have hcS : S.card = G'.card := by
    rw [← Finset.card_image_of_injective S hzinj]
    congr 1
    apply Finset.coe_injective
    rw [Finset.coe_image, hzS]
  rw [hcS] at hheight
  have hle : Ideal.span (G' : Set B) ≤ I := by
    rw [← hGI]; exact Ideal.span_mono (by exact_mod_cast hG'G)
  have h2 : I.height ≤ G'.card := by
    have h3 : (N : ℕ∞) = G'.card + T'.card := by rw [← hsum]; push_cast; rfl
    have h4 : (T'.card : ℕ∞) ≤ T.card := by exact_mod_cast Finset.card_le_card hT'T
    have h5 : I.height + T.card ≤ G'.card + T.card := by
      calc I.height + T.card ≤ N := hht
        _ = G'.card + T'.card := h3
        _ ≤ G'.card + T.card := by gcongr
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h5
  have heq : Ideal.span (G' : Set B) = I :=
    haveI := hprime
    Ideal.eq_of_le_of_height_le _ hle (by rw [hheight]; exact h2)
  exact ⟨G', hG'G, heq, by rw [← heq, hheight]⟩

theorem isRegularLocalRing_iff_spanFinrank_le_height (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    IsRegularLocalRing R ↔ ((maximalIdeal R).spanFinrank : ℕ∞) ≤ (maximalIdeal R).height := by
  constructor
  · intro h
    have h1 := h.spanFinrank_maximalIdeal
    rw [← maximalIdeal_height_eq_ringKrullDim] at h1
    exact_mod_cast h1.le
  · intro h
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [← maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast h

theorem spanFinrank_span_finset_le_card {R : Type u} [CommRing R] (s : Finset R) :
    (Ideal.span (s : Set R)).spanFinrank ≤ s.card := by
  have h := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) s.finite_toSet
  rwa [Set.ncard_coe_finset] at h

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank in
theorem regularIffOfFlatRegularClosedFiber : RegularIffOfFlatRegularClosedFiber.{u} := by
  intro A B _ _ _ _ _ _ _ _ _ hF
  classical
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have := hF
  set I : Ideal B := (maximalIdeal A).map (algebraMap A B) with hI
  have hover : maximalIdeal A = Ideal.comap (algebraMap A B) (maximalIdeal B) :=
    Ideal.LiesOver.over (P := maximalIdeal B) (p := maximalIdeal A)
  have hIn : I ≤ maximalIdeal B := by
    rw [hI, Ideal.map_le_iff_le_comap, ← hover]
  have hFdom : IsDomain (B ⧸ I) := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  have hIp : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).1 hFdom
  have hIlies : I.LiesOver (maximalIdeal A) :=
    ⟨le_antisymm Ideal.le_comap_map ((Ideal.comap_mono hIn).trans hover.ge)⟩
  have hmapn : (maximalIdeal B).map (Ideal.Quotient.mk I) = maximalIdeal (B ⧸ I) := by
    have hc : (maximalIdeal (B ⧸ I)).comap (Ideal.Quotient.mk I) = maximalIdeal B :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective)
    rw [← hc, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have hdim := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal B)
  rw [← hI, hmapn] at hdim
  have hIht : I.height ≤ (maximalIdeal A).height := by
    have h := Ideal.height_le_height_add_of_liesOver (maximalIdeal A) I
    rw [← hI, Ideal.map_quotient_self] at h
    simpa using h
  have hFeq : ((maximalIdeal (B ⧸ I)).spanFinrank : ℕ∞) = (maximalIdeal (B ⧸ I)).height :=
    le_antisymm ((isRegularLocalRing_iff_spanFinrank_le_height _).1 hF) (Ideal.height_le_spanFinrank _ Ideal.IsPrime.ne_top')
  have hfgA : (maximalIdeal A).FG := (maximalIdeal A).fg_of_isNoetherianRing
  have hfgF : (maximalIdeal (B ⧸ I)).FG := (maximalIdeal (B ⧸ I)).fg_of_isNoetherianRing
  set GA : Finset A := (Submodule.FG.finite_generators hfgA).toFinset with hGA
  set gens : Finset (B ⧸ I) := (Submodule.FG.finite_generators hfgF).toFinset with hGens
  have hGAspan : Ideal.span (GA : Set A) = maximalIdeal A := by
    rw [hGA, Set.Finite.coe_toFinset]; exact (maximalIdeal A).span_generators
  have hGFspan : Ideal.span (gens : Set (B ⧸ I)) = maximalIdeal (B ⧸ I) := by
    rw [hGens, Set.Finite.coe_toFinset]; exact (maximalIdeal (B ⧸ I)).span_generators
  have hGAcard : GA.card = (maximalIdeal A).spanFinrank := by
    rw [← Submodule.FG.generators_ncard hfgA, Set.ncard_eq_toFinset_card _ (Submodule.FG.finite_generators hfgA)]
  have hGFcard : gens.card = (maximalIdeal (B ⧸ I)).spanFinrank := by
    rw [← Submodule.FG.generators_ncard hfgF, Set.ncard_eq_toFinset_card _ (Submodule.FG.finite_generators hfgF)]
  have hsurj : Set.SurjOn (Ideal.Quotient.mk I) (maximalIdeal B : Set B) (gens : Set (B ⧸ I)) := by
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨x, ?_, rfl⟩
    have hxF : Ideal.Quotient.mk I x ∈ maximalIdeal (B ⧸ I) := by
      rw [← hGFspan]; exact Ideal.subset_span hy
    by_contra hx
    have hu : IsUnit x := (IsLocalRing.notMem_maximalIdeal).mp hx
    exact (mem_maximalIdeal _).mp hxF (hu.map _)
  obtain ⟨o, hon, hoinj, hoimg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
  have hocard : o.card = gens.card := by rw [← hoimg, Finset.card_image_of_injOn hoinj]
  set G : Finset B := GA.image (algebraMap A B) with hG
  have hGspan : Ideal.span (G : Set B) = I := by
    rw [hG, Finset.coe_image, ← Ideal.map_span, hGAspan]
  have hspan : Ideal.span ((G : Set B) ∪ (o : Set B)) = maximalIdeal B := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (hx | hx)
      · exact hIn (hGspan ▸ Ideal.subset_span hx)
      · exact hon hx
    · intro x hx
      rw [Ideal.span_union, hGspan]
      have h1 : Ideal.Quotient.mk I x ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (o : Set B)) := by
        rw [Ideal.map_span, ← Finset.coe_image, hoimg, hGFspan, ← hmapn]
        exact Ideal.mem_map_of_mem _ hx
      have h2 := Ideal.mem_comap.mpr h1
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at h2
      rwa [sup_comm]
  constructor
  · intro hA
    have hA' := (isRegularLocalRing_iff_spanFinrank_le_height A).1 hA
    apply (isRegularLocalRing_iff_spanFinrank_le_height B).2
    have hcard : (maximalIdeal B).spanFinrank ≤ GA.card + o.card := by
      have h1 : Ideal.span ((G : Set B) ∪ (o : Set B)) = Ideal.span ((G ∪ o : Finset B) : Set B) := by
        rw [Finset.coe_union]
      rw [← hspan, h1]
      refine (spanFinrank_span_finset_le_card _).trans ((Finset.card_union_le _ _).trans ?_)
      gcongr
      exact Finset.card_image_le
    rw [hdim]
    calc ((maximalIdeal B).spanFinrank : ℕ∞) ≤ ((GA.card + o.card : ℕ) : ℕ∞) := by exact_mod_cast hcard
      _ = (maximalIdeal A).spanFinrank + (maximalIdeal (B ⧸ I)).spanFinrank := by
        rw [hocard, hGAcard, hGFcard]; push_cast; rfl
      _ ≤ (maximalIdeal A).height + (maximalIdeal (B ⧸ I)).height := by rw [hFeq]; gcongr
  · intro hB
    have hht : I.height + o.card ≤ (maximalIdeal B).spanFinrank := by
      have hBeq : ((maximalIdeal B).spanFinrank : ℕ∞) = (maximalIdeal B).height :=
        le_antisymm ((isRegularLocalRing_iff_spanFinrank_le_height B).1 hB) (Ideal.height_le_spanFinrank _ Ideal.IsPrime.ne_top')
      rw [hBeq, hdim, hocard, hGFcard, hFeq]
      gcongr
    obtain ⟨G', hG'G, hG'span, hG'card⟩ := exists_subset_span_eq_card_le_height I G o hGspan hspan hht
    have hsurj2 : Set.SurjOn (algebraMap A B) (GA : Set A) (G' : Set B) := by
      intro y hy
      have := hG'G hy
      rw [hG, Finset.mem_image] at this
      obtain ⟨a, ha, rfl⟩ := this
      exact ⟨a, ha, rfl⟩
    obtain ⟨GA', -, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsurj2
    have hmap : (Ideal.span (GA' : Set A)).map (algebraMap A B) = (maximalIdeal A).map (algebraMap A B) := by
      rw [Ideal.map_span, ← Finset.coe_image, himg, hG'span]
    have hJ : Ideal.span (GA' : Set A) = maximalIdeal A := by
      have h := congrArg (Ideal.comap (algebraMap A B)) hmap
      rwa [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.comap_map_eq_self_of_faithfullyFlat] at h
    apply (isRegularLocalRing_iff_spanFinrank_le_height A).2
    calc ((maximalIdeal A).spanFinrank : ℕ∞) ≤ GA'.card := by
          rw [← hJ]; exact_mod_cast spanFinrank_span_finset_le_card GA'
      _ = G'.card := by rw [← himg, Finset.card_image_of_injOn hinj]
      _ ≤ I.height := hG'card
      _ ≤ (maximalIdeal A).height := hIht

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution
