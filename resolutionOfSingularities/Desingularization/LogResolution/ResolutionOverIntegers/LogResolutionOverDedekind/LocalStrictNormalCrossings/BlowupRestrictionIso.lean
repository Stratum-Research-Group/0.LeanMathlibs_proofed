import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BaseChangeToDVRDefs
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupPreimage

theorem isLocallyGeneratedByNonZeroDivisor_comap {X W : Scheme.{u}} [IsIntegral X] [IsIntegral W] (I : X.IdealSheafData)
    (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) (f : W ⟶ X)
    (hf : ∀ V : X.Opens, (V : Set X).Nonempty → ((f ⁻¹ᵁ V : W.Opens) : Set W).Nonempty) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap f) := by
  intro w
  obtain ⟨U, s, hxU, hs, hIU⟩ := hI (f.base w)
  obtain ⟨_, ⟨V, hV, rfl⟩, hwV, hVU⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
    (show w ∈ ((f ⁻¹ᵁ U.1 : W.Opens) : Set W) from hxU) (f ⁻¹ᵁ U.1).isOpen
  have hle : V ≤ f ⁻¹ᵁ U.1 := hVU
  let a := (f.appLE U.1 V hle).hom s
  have hid : (I.comap f).ideal ⟨V, hV⟩ = Ideal.span {a} := by
    rw [Scheme.IdealSheafData.comap_ideal_eq_span_image I f U ⟨V, hV⟩ hle {s} hIU, Set.image_singleton]
  haveI : Nonempty U.1 := ⟨⟨f.base w, hxU⟩⟩
  haveI : Nonempty V := ⟨⟨w, hwV⟩⟩
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hbo : (X.basicOpen s : Set X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    exact hs0 ((basicOpen_eq_bot_iff s).mp (SetLike.coe_injective (he.trans rfl)))
  have ha0 : a ≠ 0 := by
    intro ha
    have h1 : W.basicOpen a = V ⊓ f ⁻¹ᵁ X.basicOpen s := Scheme.basicOpen_appLE f V U.1 hle s
    rw [ha, Scheme.basicOpen_zero] at h1
    obtain ⟨x, hx⟩ := hf _ hbo
    have hirr : IsPreirreducible (Set.univ : Set W) :=
      (IrreducibleSpace.isIrreducible_univ W).isPreirreducible
    obtain ⟨y, -, hyV, hyf⟩ := hirr V (f ⁻¹ᵁ X.basicOpen s) V.isOpen (f ⁻¹ᵁ X.basicOpen s).isOpen
      ⟨w, trivial, hwV⟩ ⟨x, trivial, hx⟩
    have hy : y ∈ ((V ⊓ f ⁻¹ᵁ X.basicOpen s : W.Opens) : Set W) := ⟨hyV, hyf⟩
    rw [← h1] at hy
    simp at hy
  exact ⟨⟨V, hV⟩, a, hwV, mem_nonZeroDivisors_of_ne_zero ha0, hid⟩

theorem isRegular_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)] (x : X)
    (hx : f.base x ∈ U) (h : IsRegularLocalRing (Y.presheaf.stalk (f.base x))) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  let x' : (f ⁻¹ᵁ U : X.Opens) := ⟨x, hx⟩
  have h1 : IsIso ((f ∣_ U).stalkMap x') :=
    ((isIso_iff_isIso_stalkMap (f ∣_ U)).mp inferInstance).2 x'
  have h2 : IsIso (f.stalkMap x) :=
    ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff (morphismRestrictStalkMap f U x')).mp h1
  exact IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv

theorem exists_preimage_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)] (y : Y)
    (hy : y ∈ U) : ∃ x : X, f.base x = y := by
  obtain ⟨x', hx'⟩ := (f ∣_ U).surjective ⟨y, hy⟩
  refine ⟨x'.1, ?_⟩
  have h := congrArg Subtype.val hx'
  rwa [morphismRestrict_base_coe] at h

theorem preimage_nonempty_of_isBlowupAlongIdealSheaf {X X₁ : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (π : X₁ ⟶ X)
    (J : X.IdealSheafData) (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J) (hJ : (J.support : Set X) ≠ Set.univ)
    (V : X.Opens) (hV : (V : Set X).Nonempty) : ((π ⁻¹ᵁ V : X₁.Opens) : Set X₁).Nonempty := by
  haveI := Desingularization.Blowup.blowupIsIsoOffCenter X X₁ π J hπ
  have hne : ((J.support.compl : X.Opens) : Set X).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    apply hJ
    ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    have hx' : x ∈ ((J.support.compl : X.Opens) : Set X) := hx
    rw [hc] at hx'
    exact hx'
  have hirr : IsPreirreducible (Set.univ : Set X) :=
    (IrreducibleSpace.isIrreducible_univ X).isPreirreducible
  obtain ⟨v, hv⟩ := hV
  obtain ⟨c, hc⟩ := hne
  obtain ⟨y, -, hyV, hyJ⟩ := hirr V _ V.isOpen (J.support.compl).isOpen
    ⟨v, trivial, hv⟩ ⟨c, trivial, hc⟩
  obtain ⟨x, hx⟩ := exists_preimage_of_isIso_restrict π _ y hyJ
  exact ⟨x, show π.base x ∈ V from hx ▸ hyV⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupPreimage
