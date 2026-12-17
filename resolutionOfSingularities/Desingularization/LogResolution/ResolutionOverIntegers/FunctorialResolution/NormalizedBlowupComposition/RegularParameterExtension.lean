import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
universe u

open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersExtension

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank

theorem range_finAppend {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    Set.range (Fin.append a b) = Set.range a ∪ Set.range b := by
  ext x; constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simp⟩
    | right i => exact Or.inr ⟨i, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd n i, by simp⟩
    · exact ⟨Fin.natAdd m i, by simp⟩

theorem ncard_range_le {α : Type*} {n : ℕ} (a : Fin n → α) : (Set.range a).ncard ≤ n := by
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  simp

theorem exists_regular_parameters_extension_of_flat {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hF : IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)))
    (m : ℕ) (z : Fin m → A) (hz : Ideal.span (Set.range z) = maximalIdeal A) (hdimA : ringKrullDim A = m) :
    ∃ (d : ℕ) (t : Fin d → B), IsRegularLocalRing B ∧
      Ideal.span (Set.range (Fin.append (fun i => algebraMap A B (z i)) t)) = maximalIdeal B ∧
      ringKrullDim B = ((m + d : ℕ) : WithBot ℕ∞) := by
  classical
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have := hF
  set I : Ideal B := (maximalIdeal A).map (algebraMap A B) with hI
  have hover : maximalIdeal A = Ideal.comap (algebraMap A B) (maximalIdeal B) :=
    Ideal.LiesOver.over (P := maximalIdeal B) (p := maximalIdeal A)
  have hIn : I ≤ maximalIdeal B := by
    rw [hI, Ideal.map_le_iff_le_comap, ← hover]
  have hmapn : (maximalIdeal B).map (Ideal.Quotient.mk I) = maximalIdeal (B ⧸ I) := by
    have hc : (maximalIdeal (B ⧸ I)).comap (Ideal.Quotient.mk I) = maximalIdeal B :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective)
    rw [← hc, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have hdim := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal B)
  rw [← hI, hmapn] at hdim
  have hFeq : ((maximalIdeal (B ⧸ I)).spanFinrank : ℕ∞) = (maximalIdeal (B ⧸ I)).height :=
    le_antisymm ((isRegularLocalRing_iff_spanFinrank_le_height _).1 hF) (Ideal.height_le_spanFinrank _ Ideal.IsPrime.ne_top')
  have hfgF : (maximalIdeal (B ⧸ I)).FG := (maximalIdeal (B ⧸ I)).fg_of_isNoetherianRing
  set GF : Finset (B ⧸ I) := (Submodule.FG.finite_generators hfgF).toFinset with hGensDef
  have hGFspan : Ideal.span (GF : Set (B ⧸ I)) = maximalIdeal (B ⧸ I) := by
    rw [hGensDef, Set.Finite.coe_toFinset]; exact (maximalIdeal (B ⧸ I)).span_generators
  have hGFcard : GF.card = (maximalIdeal (B ⧸ I)).spanFinrank := by
    rw [← Submodule.FG.generators_ncard hfgF, Set.ncard_eq_toFinset_card _ (Submodule.FG.finite_generators hfgF)]
  have hsurj : Set.SurjOn (Ideal.Quotient.mk I) (maximalIdeal B : Set B) (GF : Set (B ⧸ I)) := by
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨x, ?_, rfl⟩
    have hxF : Ideal.Quotient.mk I x ∈ maximalIdeal (B ⧸ I) := by
      rw [← hGFspan]; exact Ideal.subset_span hy
    by_contra hx
    have hu : IsUnit x := (IsLocalRing.notMem_maximalIdeal).mp hx
    exact (mem_maximalIdeal _).mp hxF (hu.map _)
  obtain ⟨o, hon, hoinj, hoimg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
  have hocard : o.card = GF.card := by rw [← hoimg, Finset.card_image_of_injOn hoinj]
  have hGspan : Ideal.span (Set.range (fun i => algebraMap A B (z i))) = I := by
    rw [show Set.range (fun i => algebraMap A B (z i)) = algebraMap A B '' Set.range z from
      (Set.range_comp _ _).symm ▸ rfl, ← Ideal.map_span, hz]
  set t : Fin o.card → B := fun i => (o.equivFin.symm i : B) with ht
  have hrt : Set.range t = (o : Set B) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact (o.equivFin.symm i).2
    · intro hx; exact ⟨o.equivFin ⟨x, hx⟩, by simp [ht]⟩
  have hspan : Ideal.span (Set.range (Fin.append (fun i => algebraMap A B (z i)) t)) = maximalIdeal B := by
    rw [range_finAppend, hrt]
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
  have hhtA : (maximalIdeal A).height = m := by
    have h := (maximalIdeal_height_eq_ringKrullDim (R := A)).trans hdimA
    exact_mod_cast h
  have hhtB : (maximalIdeal B).height = ((m + o.card : ℕ) : ℕ∞) := by
    rw [hdim, hhtA, ← hFeq, ← hGFcard, ← hocard]; push_cast; rfl
  have hcard : (maximalIdeal B).spanFinrank ≤ m + o.card := by
    rw [← hspan]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    exact ncard_range_le _
  refine ⟨o.card, t, (isRegularLocalRing_iff_spanFinrank_le_height B).2 ?_, hspan, ?_⟩
  · rw [hhtB]; exact_mod_cast hcard
  · rw [← maximalIdeal_height_eq_ringKrullDim, hhtB]; rfl

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersExtension
