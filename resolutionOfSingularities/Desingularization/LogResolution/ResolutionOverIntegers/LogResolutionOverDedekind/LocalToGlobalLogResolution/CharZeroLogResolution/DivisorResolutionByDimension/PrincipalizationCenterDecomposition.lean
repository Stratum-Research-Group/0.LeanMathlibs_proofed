import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.CoordinateProjection
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.OpenSncBoundaryLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SmoothOfRegular
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace StalkwisePrincipalCenter

theorem colon_self_eq_top {R : Type u} [CommRing R] (I : Ideal R) : I.colon ((I : Ideal R) : Set R) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Submodule.mem_colon.2 fun y hy => by rwa [one_smul]

theorem colon_top_eq {R : Type u} [CommRing R] (I : Ideal R) : I.colon (((⊤ : Ideal R) : Ideal R) : Set R) = I := by
  apply le_antisymm
  · intro x hx
    have h := Submodule.mem_colon.1 hx 1 trivial
    rwa [smul_eq_mul, mul_one] at h
  · intro x hx
    exact Submodule.mem_colon.2 fun y _ => by rw [smul_eq_mul]; exact I.mul_mem_right _ hx

theorem le_colon {Y : Scheme.{u}} [IsLocallyNoetherian Y] (C L : Y.IdealSheafData) : C ≤ ColonIdeal.colon C L := by
  rw [Scheme.IdealSheafData.le_def]
  intro U s hs
  rw [ColonIdeal.colon_ideal]
  exact Submodule.mem_colon.2 fun y _ => by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ hs

theorem ker_stalkMap_subschemeι_eq_stalkIdeal {Y : Scheme.{u}} (C' : Y.IdealSheafData) (g : C'.subscheme ⟶ Y) (hg : g = C'.subschemeι)
    (z : C'.subscheme) : RingHom.ker (g.stalkMap z).hom = stalkIdeal C' (g.base z) := by
  subst hg; exact InvertibleIdealStalks.ker_subschemeι_stalkMap C' z

theorem bijective_stalkMap_inclusion_of_stalkIdeal_eq {Y : Scheme.{u}} (C C' : Y.IdealSheafData) (hle : C ≤ C')
    (hst : ∀ y ∈ C'.support, stalkIdeal C' y = stalkIdeal C y) (z : C'.subscheme) :
    Function.Bijective ((Scheme.IdealSheafData.inclusion hle).stalkMap z).hom := by
  have hcl : IsClosedImmersion (Scheme.IdealSheafData.inclusion hle) := by
    have h1 : IsClosedImmersion (Scheme.IdealSheafData.inclusion hle ≫ C.subschemeι) := by
      rw [Scheme.IdealSheafData.inclusion_subschemeι]; infer_instance
    exact IsClosedImmersion.of_comp _ C.subschemeι
  refine ⟨?_, (Scheme.IdealSheafData.inclusion hle).stalkMap_surjective z⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := C.subschemeι.stalkMap_surjective ((Scheme.IdealSheafData.inclusion hle).base z) a
  have hk := ker_stalkMap_subschemeι_eq_stalkIdeal C' (Scheme.IdealSheafData.inclusion hle ≫ C.subschemeι)
    (Scheme.IdealSheafData.inclusion_subschemeι hle) z
  have hsupp : (Scheme.IdealSheafData.inclusion hle ≫ C.subschemeι).base z ∈ C'.support := by
    rw [Scheme.IdealSheafData.inclusion_subschemeι]
    have : C'.subschemeι.base z ∈ Set.range C'.subschemeι := ⟨z, rfl⟩
    rwa [C'.range_subschemeι] at this
  rw [hst _ hsupp] at hk
  let b' : Y.presheaf.stalk ((Scheme.IdealSheafData.inclusion hle ≫ C.subschemeι).base z) := b
  have hb : b' ∈ RingHom.ker ((Scheme.IdealSheafData.inclusion hle ≫ C.subschemeι).stalkMap z).hom := by
    refine RingHom.mem_ker.2 ?_
    have h3 := congrArg (fun φ => φ.hom b') (Scheme.Hom.stalkMap_comp (Scheme.IdealSheafData.inclusion hle) C.subschemeι z)
    exact h3.trans ha
  rw [hk] at hb
  have hb2 : b ∈ stalkIdeal C (C.subschemeι.base ((Scheme.IdealSheafData.inclusion hle).base z)) := hb
  rw [← InvertibleIdealStalks.ker_subschemeι_stalkMap] at hb2
  exact hb2

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.PrincipalizationInvariant in
theorem exists_eq_mul_smooth_of_isInvertibleAt_of_not_mem {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k)) [Smooth q]
    [LocallyOfFiniteType q] (C : Y.IdealSheafData) (hC : Smooth (C.subschemeι ≫ q)) (B : TopologicalSpace.Closeds Y)
    (hA : ∀ t : Y, t ∉ B → IsInvertibleAt C t) :
    ∃ K C' : Y.IdealSheafData, C = K * C' ∧ Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor K ∧ K ⊔ C' = ⊤ ∧ Smooth (C'.subschemeι ≫ q) ∧
      (C'.support : Set Y) ⊆ B := by
  have hN : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨H, hH⟩ : ∃ H : Y.IdealSheafData, H.support = B :=
    ⟨Scheme.IdealSheafData.vanishingIdeal B, SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal B)⟩
  obtain ⟨C', hC'⟩ : ∃ C' : Y.IdealSheafData, C' = ColonIdeal.colon C (ColonIdeal.colon C H) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Y.IdealSheafData, K = ColonIdeal.colon C C' := ⟨_, rfl⟩
  have hpos : ∀ y, stalkIdeal H y ≤ stalkIdeal C y → stalkIdeal C' y = stalkIdeal C y ∧ stalkIdeal K y = ⊤ := by
    intro y h
    have h1 : stalkIdeal C' y = stalkIdeal C y := by rw [hC']; exact (PrincipalTransformColon.stalkIdeal_colon_colon q C H hC y).1 h
    exact ⟨h1, by rw [hK, PrincipalTransformColon.stalkIdeal_colon, h1, colon_self_eq_top]⟩
  have hneg : ∀ y, ¬ stalkIdeal H y ≤ stalkIdeal C y → stalkIdeal C' y = ⊤ ∧ stalkIdeal K y = stalkIdeal C y := by
    intro y h
    have h1 : stalkIdeal C' y = ⊤ := by rw [hC']; exact (PrincipalTransformColon.stalkIdeal_colon_colon q C H hC y).2 h
    exact ⟨h1, by rw [hK, PrincipalTransformColon.stalkIdeal_colon, h1, colon_top_eq]⟩
  have hle : C ≤ C' := by rw [hC']; exact le_colon _ _
  have hst : ∀ y ∈ C'.support, stalkIdeal H y ≤ stalkIdeal C y := by
    intro y hy
    by_contra h
    exact (mem_support_iff_stalkIdeal_ne_top C' y).1 hy (hneg y h).1
  refine ⟨K, C', ?_, ?_, ?_, ?_, ?_⟩
  · apply PrincipalTransformUniqueness.ext_of_stalkIdeal_eq
    intro y
    rw [stalkIdeal_mul]
    by_cases h : stalkIdeal H y ≤ stalkIdeal C y
    · rw [(hpos y h).1, (hpos y h).2, Ideal.top_mul]
    · rw [(hneg y h).1, (hneg y h).2, Ideal.mul_top]
  · refine (isInvertibleAt_iff_isEffectiveCartier Y K).1 fun y => ?_
    by_cases h : stalkIdeal H y ≤ stalkIdeal C y
    · unfold IsInvertibleAt
      rw [(hpos y h).2]
      exact ⟨1, one_mem _, by rw [Ideal.span_singleton_one]⟩
    · have h1 : IsInvertibleAt C y := by
        rcases PrincipalTransformColon.stalkIdeal_eq_top_or_isPrime_of_smooth q C hC y with h2 | h2
        · exact absurd (h2 ▸ le_top) h
        · exact isInvertibleAt_of_isPrime_of_not_le C H y (Desingularization.LogResolution.CharZeroEmbeddedResolution.isRegularLocalRing_stalk_of_smooth q y) h2 h
            fun t ht => hA t (by rwa [hH] at ht)
      unfold IsInvertibleAt at h1 ⊢
      rwa [(hneg y h).2]
  · apply PrincipalTransformUniqueness.ext_of_stalkIdeal_eq
    intro y
    rw [stalkIdeal_top, eq_top_iff]
    by_cases h : stalkIdeal H y ≤ stalkIdeal C y
    · rw [← (hpos y h).2]; exact stalkIdeal_mono le_sup_left y
    · rw [← (hneg y h).1]; exact stalkIdeal_mono le_sup_right y
  · refine smoothOfRegularOfCharZero k _ (C'.subschemeι ≫ q) fun z => ?_
    have hb := bijective_stalkMap_inclusion_of_stalkIdeal_eq C C' hle (fun y hy => (hpos y (hst y hy)).1) z
    have hr := Desingularization.LogResolution.CharZeroEmbeddedResolution.smooth_isRegularLocalRing_stalk (C.subschemeι ≫ q) hC
      ((Scheme.IdealSheafData.inclusion hle).base z)
    exact IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective _ hb)
  · intro y hy
    have h1 : stalkIdeal H y ≠ ⊤ := by
      intro h2
      apply (mem_support_iff_stalkIdeal_ne_top C' y).1 hy
      rw [(hpos y (hst y hy)).1, eq_top_iff, ← h2]
      exact hst y hy
    have h3 := (mem_support_iff_stalkIdeal_ne_top H y).2 h1
    rwa [hH] at h3

end StalkwisePrincipalCenter

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.StalkwisePrincipalCenter in
theorem principalizationCenterDecomposition : PrincipalizationOfPrimeDivisorCenterDecomposition.{u} := by
  intro k _ _ X p _ _ _ P hP hI hE i hi
  have hN := isNoetherian_of_locallyOfFiniteType_of_quasiCompact p
  have hsm : Smooth ((Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters k X p P hI [] hE).toSequenceOfBlowups.projectionToBase i ≫ p) :=
    (Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters k X p P hI [] hE).smooth_structureMorphism i hi.le
  have hopen : IsOpen {x | IsSimpleNormalCrossingsBoundaryAt (fun _ : Unit => P) [] x} :=
    isOpenSncBoundaryLocus k X p Unit (fun _ => P) [] (fun _ => hP.1) (by simp)
  have hcl : IsClosed (nonSimpleNormalCrossingsLocus (fun _ : Unit => P) []) := by
    have : nonSimpleNormalCrossingsLocus (fun _ : Unit => P) [] = {x | IsSimpleNormalCrossingsBoundaryAt (fun _ : Unit => P) [] x}ᶜ := rfl
    rw [this]; exact hopen.isClosed_compl
  have hlft : LocallyOfFiniteType ((Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters k X p P hI [] hE).toSequenceOfBlowups.projectionToBase i ≫ p) :=
    inferInstance
  exact exists_eq_mul_smooth_of_isInvertibleAt_of_not_mem ((Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters k X p P hI [] hE).toSequenceOfBlowups.projectionToBase i ≫ p) _
    ((Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters k X p P hI [] hE).center_smooth i hi)
    ⟨_, hcl.preimage ((Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters k X p P hI [] hE).toSequenceOfBlowups.projectionToBase i).base.hom.continuous⟩
    fun t ht => isInvertibleAt_center_principalizationWithRadicalCenters k X p P hP.1 hI hE i hi t (not_not.1 ht)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
