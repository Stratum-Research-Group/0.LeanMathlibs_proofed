import Mathlib
import Desingularization.Statements
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.BlowupComp
import Together.Embedded.Statement
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.ThirdBlowup.Stalks
import Together.Embedded.Lift
import Together.Embedded.XSide.Parts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded.XSide

open Desingularization Together.Embedded

theorem isInvertibleAt_of_notMem_support {Y : Scheme.{u}} (I : Y.IdealSheafData) (y : Y)
    (hy : y ∉ (I.support : Set Y)) : IsInvertibleAt I y := by
  obtain ⟨U, hU, hyU, -⟩ := (Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
    (show y ∈ (⊤ : Y.Opens) from trivial)
  have h1 : y ∉ Y.zeroLocus (U := U) (I.ideal ⟨U, hU⟩) := by
    rw [← Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hyU]
    exact hy
  rw [Scheme.mem_zeroLocus_iff] at h1
  push Not at h1
  obtain ⟨f, hf, hyf⟩ := h1
  have hu : IsUnit ((Y.presheaf.germ U y hyU).hom f) := (Y.mem_basicOpen f y hyU).mp hyf
  have hmem : (Y.presheaf.germ U y hyU).hom f ∈ idealAt I y := by
    rw [idealAt_eq_map_germ I ⟨U, hU⟩ y hyU]
    exact Ideal.mem_map_of_mem _ hf
  refine ⟨1, one_mem _, ?_⟩
  rw [Ideal.span_singleton_one]
  exact Ideal.eq_top_of_isUnit_mem _ hmem hu

theorem effectiveCartierFactor : EffectiveCartierFactor.{u} :=
  fun _ _ _ h => ⟨liftM_isEffectiveCartier_left h, liftM_isEffectiveCartier_right h⟩

theorem invertibleAtOfEffectiveCartier : InvertibleAtOfEffectiveCartier.{u} := by
  intro Y A hA y
  obtain ⟨U, f, hyU, hf, hAU⟩ := hA y
  refine ⟨(Y.presheaf.germ U.1 y hyU).hom f,
    LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.germ_mem_nonZeroDivisors
      U hf y hyU, ?_⟩
  rw [idealAt_eq_map_germ A U y hyU, hAU, Ideal.map_span, Set.image_singleton]

theorem invertibleOverIsoLocus : InvertibleOverIsoLocus.{u} := by
  intro T W p J hp V hV t ht
  obtain ⟨z, hz⟩ := (TopCat.homeoOfIso (asIso (p ∣_ V).base)).surjective ⟨t, ht⟩
  have hpz : p.base z.1 = t := by
    have := congr_arg Subtype.val hz
    simpa [morphismRestrict_base_coe] using this
  haveI : IsIso (p.stalkMap z.1) :=
    LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.isIso_stalkMap_of_restrict
      p V z.1 z.2
  obtain ⟨g, hg, hJw⟩ := invertibleAtOfEffectiveCartier _ _ hp.1 z.1
  subst hpz
  let e := (asIso (p.stalkMap z.1)).commRingCatIsoToRingEquiv
  have hmap : (idealAt J (p.base z.1)).map (e : _ →+* _) = Ideal.span {g} := by
    rw [← hJw, ThirdBlowup.idealAt_comap]
    rfl
  refine ⟨e.symm g, ?_, ?_⟩
  · rw [mem_nonZeroDivisors_iff] at hg ⊢
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := hg.1 (e x) (by simpa using congr_arg e hx)
      simpa using this
    · have := hg.2 (e x) (by simpa using congr_arg e hx)
      simpa using this
  · rw [← Ideal.map_of_equiv (I := idealAt J (p.base z.1)) e, hmap, Ideal.map_span, Set.image_singleton]
    rfl

theorem powerInPullback : PowerInPullback.{u} := by
  intro M Y _ Z Φ φ hΦZ w
  have hle : (Scheme.IdealSheafData.vanishingIdeal Z).comap φ ≤ (Φ.comap φ).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    refine le_trans (Scheme.IdealSheafData.le_radical _) ?_
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    apply Scheme.IdealSheafData.vanishingIdeal_antimono
    intro x hx
    simp only [← SetLike.mem_coe, Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
      Set.mem_preimage, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hx ⊢
    exact hΦZ hx
  obtain ⟨U, hU, hwU, -⟩ := (Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
    (show w ∈ (⊤ : Y.Opens) from trivial)
  have hle' : idealAt ((Scheme.IdealSheafData.vanishingIdeal Z).comap φ) w ≤
      (idealAt (Φ.comap φ) w).radical := by
    rw [idealAt_eq_map_germ _ ⟨U, hU⟩ w hwU, idealAt_eq_map_germ _ ⟨U, hU⟩ w hwU]
    refine le_trans (Ideal.map_mono (hle ⟨U, hU⟩)) ?_
    rw [Scheme.IdealSheafData.radical_ideal]
    exact Ideal.map_radical_le _
  exact Ideal.exists_pow_le_of_le_radical_of_fg hle' (IsNoetherian.noetherian _)

end Together.Embedded.XSide
