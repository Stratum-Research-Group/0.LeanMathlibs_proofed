import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularOfFormallySmooth
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatDimensionFormula
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.GoingDown
open IsLocalRing

universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity

namespace FormallySmoothRegularity

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularLocalRingSpanFinrank in
theorem isRegularLocalRing_of_flat_of_closedFiber (A : Type u) (B : Type v) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hF : IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))) (hA : IsRegularLocalRing A) :
    IsRegularLocalRing B := by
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
  set GF : Finset (B ⧸ I) := (Submodule.FG.finite_generators hfgF).toFinset with hGensDef
  have hGAspan : Ideal.span (GA : Set A) = maximalIdeal A := by
    rw [hGA, Set.Finite.coe_toFinset]; exact (maximalIdeal A).span_generators
  have hGFspan : Ideal.span (GF : Set (B ⧸ I)) = maximalIdeal (B ⧸ I) := by
    rw [hGensDef, Set.Finite.coe_toFinset]; exact (maximalIdeal (B ⧸ I)).span_generators
  have hGAcard : GA.card = (maximalIdeal A).spanFinrank := by
    rw [← Submodule.FG.generators_ncard hfgA, Set.ncard_eq_toFinset_card _ (Submodule.FG.finite_generators hfgA)]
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

end FormallySmoothRegularity

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity in
theorem regularOfFlatFormallyEtaleOverRegular : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RegularOfFlatFormallyEtaleOverRegular.{u, v} := by
  intro A B _ _ _ _ _ hA hfl hfe P _
  haveI := hfl
  haveI := hfe
  let p : Ideal A := P.under A
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime P) := Localization.AtPrime.algebraOfLiesOver p P
  haveI : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) :=
    Localization.isLocalHom_localRingHom p P (algebraMap A B) Ideal.LiesOver.over
  haveI : Module.Flat (Localization.AtPrime p) (Localization.AtPrime P) := inferInstance
  haveI : IsRegularLocalRing (Localization.AtPrime p) := hA p
  haveI : Algebra.FormallySmooth B (Localization.AtPrime P) := Algebra.FormallySmooth.of_isLocalization P.primeCompl
  haveI : Algebra.FormallySmooth A (Localization.AtPrime P) := Algebra.FormallySmooth.comp A B _
  haveI : Algebra.FormallyEtale A (Localization.AtPrime p) := Algebra.FormallyEtale.of_isLocalization p.primeCompl
  haveI : Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime P) :=
    Algebra.FormallySmooth.of_restrictScalars A (Localization.AtPrime p) (Localization.AtPrime P)
  have hover : maximalIdeal (Localization.AtPrime p) =
      Ideal.comap (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) (maximalIdeal (Localization.AtPrime P)) :=
    Ideal.LiesOver.over (P := maximalIdeal (Localization.AtPrime P)) (p := maximalIdeal (Localization.AtPrime p))
  have hIn : (maximalIdeal (Localization.AtPrime p)).map (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) ≤
      maximalIdeal (Localization.AtPrime P) := by
    rw [Ideal.map_le_iff_le_comap, ← hover]
  obtain ⟨hloc, -⟩ := FlatMaximalIdeal.map_maximalIdeal_eq _ hIn
  letI : Field (Localization.AtPrime p ⧸ maximalIdeal (Localization.AtPrime p)) := Ideal.Quotient.field _
  haveI : Algebra.FormallySmooth (Localization.AtPrime p ⧸ maximalIdeal (Localization.AtPrime p))
      (Localization.AtPrime P ⧸ (maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime P))) :=
    Algebra.FormallySmooth.of_equiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (Localization.AtPrime P) (maximalIdeal (Localization.AtPrime p))).symm
  have hC := isRegularLocalRing_of_formallySmooth (Localization.AtPrime p ⧸ maximalIdeal (Localization.AtPrime p))
    (Localization.AtPrime P ⧸ (maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)))
  exact isRegularLocalRing_of_flat_of_closedFiber _ _ hC inferInstance

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
