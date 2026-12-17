import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.LocalModelGluing
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsBlowupPullbackSndOfFlat

theorem map_mem_nonZeroDivisors_of_flat {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : φ.Flat) {s : A} (hs : s ∈ nonZeroDivisors A) : φ s ∈ nonZeroDivisors B := by
  let _ := φ.toAlgebra
  have : Module.Flat A B := hφ
  have hreg : IsSMulRegular B s := Module.Flat.isSMulRegular_of_nonZeroDivisors hs
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  apply hreg
  show s • y = s • (0 : B)
  rw [Algebra.smul_def, smul_zero, RingHom.algebraMap_toAlgebra, mul_comm]
  exact hy

theorem exists_affineOpen_mem_le {X : Scheme.{u}} (x : X) (W : X.Opens) (hx : x ∈ W) :
    ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ (V : X.Opens) ≤ W := by
  obtain ⟨Vs, hVs, hxV, hVW⟩ :=
    (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open
      (show x ∈ (W : Set X) from hx) W.isOpen
  obtain ⟨V, hVmem, rfl⟩ := hVs
  exact ⟨⟨V, hVmem⟩, hxV, fun y hy => hVW hy⟩

theorem isLocallyGeneratedByNonZeroDivisor_comap_of_flat (hCA : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IdealSheafComapAffineEqMap.{u}) {X W : Scheme.{u}} {J : W.IdealSheafData}
    (hJ : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor J) (g : X ⟶ W) [Flat g] :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (J.comap g) := by
  intro x
  obtain ⟨V, s, hxV, hs, hVs⟩ := hJ (g.base x)
  obtain ⟨V', hxV', hle⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsBlowupPullbackSndOfFlat.exists_affineOpen_mem_le x (g ⁻¹ᵁ (V : W.Opens)) hxV
  refine ⟨V', (g.appLE V.1 V'.1 hle).hom s, hxV', ?_, ?_⟩
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsBlowupPullbackSndOfFlat.map_mem_nonZeroDivisors_of_flat _ (g.flat_appLE V.2 V'.2 hle) hs
  · rw [hCA X W g J V V' hle, hVs, Ideal.map_span, Set.image_singleton]

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsBlowupPullbackSndOfFlat

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

theorem isBlowupPullbackSndOfFlat : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsBlowupPullbackSndOfFlat.{u} := by
  intro hCA Y W P π I j _ hb
  have h : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I := hb
  show Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd π j) (I.comap j)
  constructor
  · have h1 : (I.comap j).comap (pullback.snd π j)
        = (I.comap π).comap (pullback.fst π j) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        pullback.condition]
    rw [h1]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsBlowupPullbackSndOfFlat.isLocallyGeneratedByNonZeroDivisor_comap_of_flat hCA h.1 (pullback.fst π j)
  · intro T g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨a, ha, hu⟩ := h.2 T (g ≫ j) hg
    refine ⟨pullback.lift a g ha, pullback.lift_snd _ _ _, ?_⟩
    intro b hb
    have hb' : b ≫ pullback.snd π j = g := hb
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst]
      refine hu _ ?_
      show (b ≫ pullback.fst π j) ≫ π = g ≫ j
      rw [Category.assoc, pullback.condition, ← Category.assoc, hb']
    · rw [pullback.lift_snd, hb']

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
