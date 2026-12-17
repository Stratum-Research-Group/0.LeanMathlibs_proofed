import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.AdmissibleEnd
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceOffCenter
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.OpenSncBoundaryLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransform
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAtOpenImmersion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.SncAtIsoStalkMap
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.CotangentLinearIndependentGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Classical

namespace SncBoundaryOfRegularSubscheme

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem isSncIdealFamily_unique_eq_top_or_span {O : Type u} [CommRing O] [IsLocalRing O] (H : Ideal O) (hs : IsSncIdealFamily O ⊤ (fun _ : Unit => H)) :
    H = ⊤ ∨ ∃ z, z ∈ maximalIdeal O ∧ z ∉ maximalIdeal O ^ 2 ∧ H = Ideal.span {z} := by
  obtain ⟨-, f0, hf, hind⟩ := SncLocusOpen.isRegularLocalRing_and_exists_generators_of_isSncIdealFamily _ hs
  by_cases hu : IsUnit (f0 ())
  · left
    rw [hf (), Ideal.span_singleton_eq_top]
    exact hu
  · right
    have h1 := hind {()} (fun j _ => hu)
    have hc : ({()} : Finset Unit).card = 1 := Finset.card_singleton _
    refine ⟨f0 (), (mem_maximalIdeal _).2 hu, fun h2 => ?_, hf ()⟩
    have hsub : Subsingleton (Fin ({()} : Finset Unit).card) := by rw [hc]; infer_instance
    have i0 : Fin ({()} : Finset Unit).card := ⟨0, by rw [hc]; exact Nat.one_pos⟩
    have h3 := h1.2 (fun _ => 1) (by
      rw [Fintype.sum_subsingleton _ i0, one_mul]
      exact h2) i0
    exact (mem_maximalIdeal _).1 h3 isUnit_one

theorem isSncIdealFamily_span_singleton_of_notMem_sq {O : Type u} [CommRing O] [IsLocalRing O] (hreg : IsRegularLocalRing O) (z : O) (hz : z ∈ maximalIdeal O)
    (hz2 : z ∉ maximalIdeal O ^ 2) : IsSncIdealFamily O ⊤ (fun _ : Unit => Ideal.span {z}) := by
  have hc : ({()} : Finset Unit).card = 1 := Finset.card_singleton _
  have hsub : Subsingleton (Fin ({()} : Finset Unit).card) := by rw [hc]; infer_instance
  refine SncLocusOpen.isSncIdealFamily_span_of_linearIndependentCotangent hreg {()} (fun _ => z) (fun j hj => absurd (Finset.mem_singleton.2 rfl) hj) ⟨fun _ => hz, ?_⟩
  intro r hr i
  rw [Fintype.sum_subsingleton _ i] at hr
  by_contra hri
  have hu : IsUnit (r i) := by
    by_contra h
    exact hri ((mem_maximalIdeal _).2 h)
  exact hz2 ((Ideal.unit_mul_mem_iff_mem _ hu).1 hr)

theorem isSncIdealFamily_top {O : Type u} [CommRing O] [IsLocalRing O] (hreg : IsRegularLocalRing O) : IsSncIdealFamily O ⊤ (fun _ : Unit => (⊤ : Ideal O)) := by
  have h := SncLocusOpen.isSncIdealFamily_span_of_linearIndependentCotangent hreg (∅ : Finset Unit) (fun _ => (1 : O)) (fun _ _ => isUnit_one)
    ⟨fun i => absurd i.2 (by simp), fun r _ i => absurd i.2 (by simp)⟩
  simpa [Ideal.span_singleton_one] using h

theorem isRegularLocalRing_of_ker_eq_span_of_notMem_sq {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] (hreg : IsRegularLocalRing R)
    (φ : R →+* S) (hφ : Function.Surjective φ) (z : R) (hz : z ∈ maximalIdeal R) (hz2 : z ∉ maximalIdeal R ^ 2)
    (hk : RingHom.ker φ = Ideal.span {z}) : IsRegularLocalRing S ∧ ringKrullDim S + 1 = ringKrullDim R := by
  have e : (R ⧸ Ideal.span ({z} : Set R)) ≃+* S :=
    (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)
  have h1 := IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hz hz2
  refine ⟨IsRegularLocalRing.of_ringEquiv e, ?_⟩
  rw [← ringKrullDim_eq_of_ringEquiv e]
  exact IsRegularLocalRing.ringKrullDim_quotient_span_singleton_add_one hz hz2

theorem notMem_maximalIdeal_sq_of_ker_eq_span {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] (hreg : IsRegularLocalRing R)
    (hS : IsRegularLocalRing S) (φ : R →+* S) (hφ : Function.Surjective φ) (z : R) (hz0 : z ≠ 0)
    (hk : RingHom.ker φ = Ideal.span {z}) : z ∈ maximalIdeal R ∧ z ∉ maximalIdeal R ^ 2 := by
  have e : (R ⧸ Ideal.span ({z} : Set R)) ≃+* S :=
    (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)
  have hzm : z ∈ maximalIdeal R := by
    rw [mem_maximalIdeal]
    intro hu
    have : φ z = 0 := by
      have : z ∈ RingHom.ker φ := by rw [hk]; exact Ideal.mem_span_singleton_self z
      exact this
    have h1 := hu.map φ
    rw [this] at h1
    exact not_isUnit_zero h1
  refine ⟨hzm, fun h2 => ?_⟩
  have hle : Ideal.span ({z} : Set R) ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).2 hzm
  have : IsRegularLocalRing (R ⧸ Ideal.span ({z} : Set R)) := IsRegularLocalRing.of_ringEquiv e.symm
  have h3 := StrictNormalCrossingsLocusOpen.mem_maximalIdeal_mul_of_mem_sq (Ideal.span ({z} : Set R)) hle (Ideal.mem_span_singleton_self z) h2
  rw [Ideal.mem_mul_span_singleton] at h3
  obtain ⟨a, ha, haz⟩ := h3
  have hdom := IsRegularLocalRing.isDomain R
  have h4 : (a - 1) * z = 0 := by rw [sub_mul, haz, one_mul, sub_self]
  rcases mul_eq_zero.1 h4 with h5 | h5
  · have : a = 1 := sub_eq_zero.1 h5
    rw [this] at ha
    exact (mem_maximalIdeal _).1 ha isUnit_one
  · exact hz0 h5

theorem false_of_isSncIdealFamily_of_le_of_ne {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} (H : ι → Ideal O) (hs : IsSncIdealFamily O ⊤ H) (i j : ι) (hij : i ≠ j)
    (hle : H i ≤ H j) (hj : H j ≠ ⊤) : False := by
  obtain ⟨-, f0, hf, hind⟩ := SncLocusOpen.isRegularLocalRing_and_exists_generators_of_isSncIdealFamily _ hs
  have huj : ¬ IsUnit (f0 j) := fun hu => hj (by rw [hf j, Ideal.span_singleton_eq_top]; exact hu)
  have hui : ¬ IsUnit (f0 i) := fun hu =>
    hj (top_le_iff.1 (by rw [← Ideal.span_singleton_eq_top.2 hu, ← hf i]; exact hle))
  obtain ⟨c, hc⟩ : ∃ c, c * f0 j = f0 i := by
    rw [← Ideal.mem_span_singleton', ← hf j]
    exact hle (by rw [hf i]; exact Ideal.mem_span_singleton_self _)
  have h1 := hind {i, j} (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hui
    · rw [Finset.mem_singleton.1 hx]; exact huj)
  have hiT : i ∈ ({i, j} : Finset ι) := by simp
  let g : ι → O := fun x => (if x = i then 1 else -c) * f0 x
  have hsum : ∑ n : Fin ({i, j} : Finset ι).card,
      (if ((({i, j} : Finset ι).equivFin.symm n : ({i, j} : Finset ι)) : ι) = i then 1 else -c) *
        f0 (({i, j} : Finset ι).equivFin.symm n) = 0 := by
    rw [Equiv.sum_comp ({i, j} : Finset ι).equivFin.symm (fun x : ({i, j} : Finset ι) => g x),
      Finset.sum_coe_sort ({i, j} : Finset ι) g, Finset.sum_pair hij]
    simp [g, hij.symm, hc]
  have h3 := h1.2 (fun n => if ((({i, j} : Finset ι).equivFin.symm n : ({i, j} : Finset ι)) : ι) = i then 1 else -c)
    (by rw [hsum]; exact zero_mem _) (({i, j} : Finset ι).equivFin ⟨i, hiT⟩)
  simp only [Equiv.symm_apply_apply, if_true] at h3
  exact (mem_maximalIdeal _).1 h3 isUnit_one

theorem isSimpleNormalCrossingsBoundaryAt_nil_iff {X : Scheme.{u}} {ι : Type} (M : ι → X.IdealSheafData) (x : X) :
    IsSimpleNormalCrossingsBoundaryAt M [] x ↔ IsSncIdealFamily (X.presheaf.stalk x) ⊤ (fun i => stalkIdeal (M i) x) := by
  unfold IsSimpleNormalCrossingsBoundaryAt IsSncAt
  rw [PrincipalizationInvariant.stalkIdeal_top]
  refine BlowupAwayFromSupport.isSncIdealFamily_iff_of_extend_top ⊤ (fun i => stalkIdeal (M i) x) _ Sum.inl Sum.inl_injective (fun _ => rfl) ?_
  rintro (i | e) h
  · exact absurd ⟨i, rfl⟩ h
  · exact e.elim0

theorem isRegularLocalRing_stalk_subscheme_of_isSimpleNormalCrossingsBoundaryAt {W : Scheme.{u}} (P : W.IdealSheafData) (y : P.subscheme)
    (h : IsSimpleNormalCrossingsBoundaryAt (fun _ : Unit => P) [] (P.subschemeι.base y)) :
    IsRegularLocalRing (P.subscheme.presheaf.stalk y) ∧
      ringKrullDim (P.subscheme.presheaf.stalk y) + 1 = ringKrullDim (W.presheaf.stalk (P.subschemeι.base y)) := by
  have hs := (isSimpleNormalCrossingsBoundaryAt_nil_iff _ _).1 h
  have hk := InvertibleIdealStalks.ker_subschemeι_stalkMap P y
  have hφ := P.subschemeι.stalkMap_surjective y
  rcases isSncIdealFamily_unique_eq_top_or_span _ hs with h1 | ⟨z, hz, hz2, hH⟩
  · exfalso
    have h2 : (1 : W.presheaf.stalk (P.subschemeι.base y)) ∈ RingHom.ker (P.subschemeι.stalkMap y).hom := by
      rw [hk, h1]; trivial
    rw [RingHom.mem_ker, map_one] at h2
    exact one_ne_zero h2
  · exact isRegularLocalRing_of_ker_eq_span_of_notMem_sq hs.1 _ hφ z hz hz2 (hk.trans hH)

theorem isSimpleNormalCrossingsBoundaryAt_of_isRegular_subscheme {W : Scheme.{u}} (P : W.IdealSheafData) (hP : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor P) (x : W)
    (hx : IsRegularLocalRing (W.presheaf.stalk x)) (h : ∀ y : P.subscheme, IsRegularLocalRing (P.subscheme.presheaf.stalk y)) :
    IsSimpleNormalCrossingsBoundaryAt (fun _ : Unit => P) [] x := by
  rw [isSimpleNormalCrossingsBoundaryAt_nil_iff]
  by_cases hxs : x ∈ P.support
  · obtain ⟨y, rfl⟩ : x ∈ Set.range P.subschemeι.base := by
      rw [P.range_subschemeι]; exact hxs
    obtain ⟨e, he, hPe⟩ := PrincipalTransformUniqueness.exists_nonZeroDivisor_stalkIdeal_eq_span hP (P.subschemeι.base y)
    have h1 := notMem_maximalIdeal_sq_of_ker_eq_span hx (h y) _ (P.subschemeι.stalkMap_surjective y) e (nonZeroDivisors.ne_zero he)
      ((InvertibleIdealStalks.ker_subschemeι_stalkMap P y).trans hPe)
    rw [hPe]
    exact isSncIdealFamily_span_singleton_of_notMem_sq hx e h1.1 h1.2
  · have h1 : stalkIdeal P x = ⊤ := by
      by_contra hne
      exact hxs ((PrincipalizationInvariant.mem_support_iff_stalkIdeal_ne_top P x).2 hne)
    rw [h1]
    exact isSncIdealFamily_top hx

theorem isInvertibleAt_comap_subschemeι {W : Scheme.{u}} (P D : W.IdealSheafData) (hirr : IsIrreducible (P.support : Set W))
    (hD : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) (hn : ¬ (P.support : Set W) ⊆ D.support) (y : P.subscheme)
    (hdom : IsDomain (P.subscheme.presheaf.stalk y)) : IsInvertibleAt (D.comap P.subschemeι) y := by
  obtain ⟨g, hg, hDg⟩ := PrincipalTransformUniqueness.exists_nonZeroDivisor_stalkIdeal_eq_span hD (P.subschemeι.base y)
  refine ⟨(P.subschemeι.stalkMap y).hom g, ?_, ?_⟩
  · apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    have hgP : g ∈ stalkIdeal P (P.subschemeι.base y) := by
      rw [← InvertibleIdealStalks.ker_subschemeι_stalkMap P y]; exact h0
    have hle : stalkIdeal D (P.subschemeι.base y) ≤ stalkIdeal P (P.subschemeι.base y) := by
      rw [hDg, Ideal.span_singleton_le_iff_mem]; exact hgP
    apply hn
    have hη : closure {hirr.genericPoint} = (P.support : Set W) := hirr.isGenericPoint_genericPoint P.support.isClosed
    have hyP : P.subschemeι.base y ∈ (P.support : Set W) := by
      rw [← P.range_subschemeι]; exact ⟨y, rfl⟩
    have hsp : hirr.genericPoint ⤳ P.subschemeι.base y := by
      rw [specializes_iff_mem_closure, hη]; exact hyP
    have hηP : hirr.genericPoint ∈ P.support := by
      have : hirr.genericPoint ∈ closure {hirr.genericPoint} := subset_closure rfl
      rw [hη] at this; exact this
    have hηD : hirr.genericPoint ∈ D.support := by
      rw [PrincipalizationInvariant.mem_support_iff_stalkIdeal_ne_top] at hηP ⊢
      intro htop
      apply hηP
      rw [stalkIdealGeneralizationEqMap W P _ _ hsp]
      rw [stalkIdealGeneralizationEqMap W D _ _ hsp] at htop
      exact top_le_iff.1 (htop ▸ Ideal.map_mono hle)
    rw [← hη]
    exact closure_minimal (Set.singleton_subset_iff.2 hηD) D.support.isClosed
  · rw [PrincipalizationInvariant.stalkIdeal_comap, hDg, Ideal.map_span, Set.image_singleton]

theorem exists_isIso_subscheme_of_isClosedImmersion {Y W : Scheme.{u}} (j : Y ⟶ W) [IsClosedImmersion j] [IsReduced Y] (P : W.IdealSheafData)
    (hP : P = Scheme.IdealSheafData.vanishingIdeal P.support) (hr : Set.range j.base = (P.support : Set W)) :
    ∃ e : Y ⟶ P.subscheme, IsIso e ∧ e ≫ P.subschemeι = j := by
  have hnil : Y.nilradical = ⊥ := by
    ext U : 2
    simp only [Scheme.nilradical, Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
    exact nilradical_eq_zero _
  have hk : j.ker = P := by
    rw [hP, ← Scheme.IdealSheafData.map_bot, ← hnil, ← Scheme.IdealSheafData.vanishingIdeal_top,
      Scheme.IdealSheafData.map_vanishingIdeal]
    congr 1
    apply TopologicalSpace.Closeds.ext
    simp only [TopologicalSpace.Closeds.coe_closure, TopologicalSpace.Closeds.coe_top, Set.image_univ]
    rw [hr]
    exact P.support.isClosed.closure_eq
  subst hk
  exact ⟨j.toImage, inferInstance, j.toImage_imageι⟩

end SncBoundaryOfRegularSubscheme

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
