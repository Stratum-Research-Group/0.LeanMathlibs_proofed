import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.IdealSectionsFromBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ConductorBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntrinsicIdealBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift

theorem sigmaDesc_comp_eq_sigmaMap_comp {ι : Type u} {Y : Scheme.{u}} {X W : ι → Scheme.{u}} (ν : ∀ i, X i ⟶ Y)
    (ρ : ∀ i, W i ⟶ X i) :
    Sigma.desc (fun i => ρ i ≫ ν i) = Limits.Sigma.map ρ ≫ Sigma.desc ν := by
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_desc, Sigma.ι_map_assoc, Sigma.ι_desc]

theorem base_eq_sigmaDesc_base_ι {ι : Type u} {Y : Scheme.{u}} {X : ι → Scheme.{u}} (ν : ∀ i, X i ⟶ Y) (i : ι) (x : X i) :
    (ν i).base x = (Sigma.desc ν).base ((Sigma.ι X i).base x) := by
  rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ConductorBlowupOfNormalization

theorem conductorBlowupOfNormalization_of_sigmaDesc (hN : NormalizationIsoNearRegularPoint.{u}) (hF : SigmaDescIsFinite.{u}) (hB : SigmaBlowupIsBlowup.{u})
    (hE : SigmaIsEffectiveCartierOfComap.{u}) : ConductorBlowupOfNormalization.{u} := by
  intro Y _ hred ι _ X ν hfin hnorm
  have : IsReduced Y := hred
  have : IsFinite (Sigma.desc ν) := hF ι Y X ν hfin
  obtain ⟨s, hs⟩ := exists_pow_forall_idealSectionsComeFromBase (Sigma.desc ν)
  obtain ⟨V, hVd, hVpd, hVi⟩ := hnorm.2
  have hinj : ∀ U : Y.affineOpens, Function.Injective ((Sigma.desc ν).app U.1).hom :=
    fun U => app_injective_of_isReduced (Sigma.desc ν) V hVd hVi U.1
  refine ⟨(nonIsoLocusIdeal (Sigma.desc ν)) ^ s, ?_, ?_, ?_⟩
  · intro y hy hreg
    obtain ⟨U, hyU, hU⟩ := hN Y hred ι X ν hfin hnorm y hreg
    have h1 : y ∈ ((nonIsoLocusIdeal (Sigma.desc ν)).support : Set Y) := Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.support_pow_le _ s hy
    rw [coe_support_nonIsoLocusIdeal] at h1
    exact h1 ⟨U, hyU, hU⟩
  · intro i hbot
    have : IsIntegral (X i) := (hnorm.1 i).1
    obtain ⟨x0⟩ : Nonempty (X i) := inferInstance
    obtain ⟨z, hz1, hz2⟩ := hVpd.inter_open_nonempty _ (Sigma.ι X i).isOpenEmbedding.isOpen_range
      ⟨_, x0, rfl⟩
    obtain ⟨x, rfl⟩ := hz1
    have hx : x ∉ (((nonIsoLocusIdeal (Sigma.desc ν)) ^ s).comap (ν i)).support := by
      rw [Scheme.IdealSheafData.support_comap]
      intro hmem
      have h1 : (ν i).base x ∈ ((nonIsoLocusIdeal (Sigma.desc ν)).support : Set Y) :=
        Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.support_pow_le _ s hmem
      rw [coe_support_nonIsoLocusIdeal, base_eq_sigmaDesc_base_ι ν i x] at h1
      exact h1 ⟨V, hz2, hVi⟩
    rw [hbot] at hx
    exact hx (by rw [Scheme.IdealSheafData.support_bot]; exact Set.mem_univ x)
  · intro W ρ MM hρ hcc
    obtain ⟨M, hMc, hMb⟩ := hB ι X W ρ MM hρ
    set q := Sigma.desc ν with hq
    set cc := (nonIsoLocusIdeal q) ^ s with hcc_def
    set L : (∐ X).IdealSheafData := cc.comap q * M with hL_def
    have hgood : ∀ U : Y.affineOpens, IdealSectionsComeFromBase q (cc.comap q) U := by
      intro U
      rw [hcc_def, Scheme.IdealSheafData.comap_pow]
      exact hs U
    have hLle : L ≤ cc.comap q := fun U => by
      simp only [hL_def, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      exact Submodule.mul_le.2 fun a ha b _ => Ideal.mul_mem_right b _ ha
    have hmodL : ∀ U : Y.affineOpens, ∀ y ∈ L.ideal ⟨q ⁻¹ᵁ U.1, U.2.preimage q⟩,
        ∃ x ∈ (L.map q).ideal U, (q.app U.1).hom x = y := by
      intro U y hy
      obtain ⟨x, hx⟩ := hgood U y (hLle _ hy)
      refine ⟨x, ?_, hx⟩
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
      rw [Ideal.mem_comap, hx]
      exact hy
    have hKq : (L.map q).comap q = L := by
      refine le_antisymm (Scheme.IdealSheafData.comap_map_le _ _) ?_
      refine Scheme.IdealSheafData.le_of_iSup_eq_top
        (fun U : Y.affineOpens => (⟨q ⁻¹ᵁ U.1, U.2.preimage q⟩ : (∐ X).affineOpens)) ?_ ?_
      · refine eq_top_iff.2 fun z _ => ?_
        obtain ⟨U, hU⟩ := Scheme.exists_affineOpens_mem (q.base z)
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨U, hU⟩
      · intro U y hy
        obtain ⟨x, hxK, rfl⟩ := hmodL U y hy
        rw [Scheme.Hom.app_eq_appLE]
        exact Scheme.IdealSheafData.appLE_mem_comap_ideal (L.map q) q U ⟨_, U.2.preimage q⟩ le_rfl hxK
    have hmod : ∀ U : Y.affineOpens, ∀ y ∈ ((L.map q).comap q).ideal ⟨q ⁻¹ᵁ U.1, U.2.preimage q⟩,
        ∃ x ∈ (L.map q).ideal U, (q.app U.1).hom x = y := by
      intro U y hy
      rw [hKq] at hy
      exact hmodL U y hy
    refine ⟨L.map q, ?_, ?_⟩
    · have hcl : IsClosed ((cc.support : Set Y) ∪ ⋃ i, (ν i).base '' ((MM i).support : Set (X i))) :=
        cc.support.isClosed.union (isClosed_iUnion_of_finite fun i =>
          (ν i).isClosedMap _ (MM i).support.isClosed)
      rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
      refine closure_minimal ?_ hcl
      rintro _ ⟨z, hz, rfl⟩
      rw [hL_def, Scheme.IdealSheafData.support_mul] at hz
      rcases hz with hz | hz
      · left
        rw [Scheme.IdealSheafData.support_comap] at hz
        exact hz
      · right
        obtain ⟨⟨i, x⟩, rfl⟩ := (sigmaMk X).surjective z
        rw [sigmaMk_mk] at hz ⊢
        have hx : x ∈ ((M.comap (Sigma.ι X i)).support : Set (X i)) := by
          rw [Scheme.IdealSheafData.support_comap]
          exact hz
        rw [hMc i] at hx
        exact Set.mem_iUnion.2 ⟨i, x, hx, base_eq_sigmaDesc_base_ι ν i x⟩
    · rw [sigmaDesc_comp_eq_sigmaMap_comp]
      refine ⟨?_, ?_⟩
      · rw [Scheme.IdealSheafData.comap_comp, hKq, hL_def, Scheme.IdealSheafData.comap_mul]
        refine isLocallyPrincipalNonZeroDivisor_mul ?_ hMb.1
        refine hE ι W _ fun i => ?_
        have e : Sigma.ι W i ≫ Limits.Sigma.map ρ ≫ q = ρ i ≫ ν i := by
          rw [Sigma.ι_map_assoc, hq, Sigma.ι_desc]
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc, e,
          Scheme.IdealSheafData.comap_comp]
        exact hcc i
      · intro T g hg
        obtain ⟨h, hh⟩ := exists_lift_of_isLocallyPrincipalNonZeroDivisor q (L.map q) hinj hmod g hg
        have hLh : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (L.comap h) := by
          rw [← hKq, ← Scheme.IdealSheafData.comap_comp, hh]
          exact hg
        rw [hL_def, Scheme.IdealSheafData.comap_mul] at hLh
        have hM : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (M.comap h) := isLocallyPrincipalNonZeroDivisor_right_of_mul hLh
        obtain ⟨l, hl, hlu⟩ := hMb.2 T h hM
        refine ⟨l, show l ≫ Limits.Sigma.map ρ ≫ q = g by rw [← Category.assoc, hl, hh],
          fun l' hl' => hlu l' ?_⟩
        exact lift_unique_of_isLocallyPrincipalNonZeroDivisor q (L.map q) hmod g hg _ _ (by rw [Category.assoc]; exact hl') hh

theorem isRegularNormalizationStalkOfRegular_of_isoNearRegular (hN : NormalizationIsoNearRegularPoint.{u}) : IsRegularNormalizationStalkOfRegular.{u} := by
  intro Y _ hred ι _ X ν hfin hnorm i y hreg
  rw [base_eq_sigmaDesc_base_ι ν i y] at hreg
  obtain ⟨U, hyU, hU⟩ := hN Y hred ι X ν hfin hnorm _ hreg
  have h1 : IsIso ((Sigma.desc ν).stalkMap ((Sigma.ι X i).base y)) :=
    BlowupCompIsBlowup.isIso_stalkMap_of_restrict (Sigma.desc ν) U _ hyU
  have h2 : IsIso ((Sigma.ι X i).stalkMap y) := inferInstance
  have e := (asIso ((Sigma.desc ν).stalkMap ((Sigma.ι X i).base y)) ≪≫
    asIso ((Sigma.ι X i).stalkMap y)).commRingCatIsoToRingEquiv
  exact IsRegularLocalRing.of_ringEquiv e

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
