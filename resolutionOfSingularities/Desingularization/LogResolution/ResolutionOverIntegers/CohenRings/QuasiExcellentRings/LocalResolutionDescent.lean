import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionDescentProperties
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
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
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem comap_maximalIdeal_localCompletion :
    (maximalIdeal (LocalCompletion A)).comap (algebraMap A (LocalCompletion A)) = maximalIdeal A := by
  refine (IsLocalRing.eq_maximalIdeal ?_)
  rw [AdicCompletion.maximalIdeal_eq_map]
  have hle : maximalIdeal A ≤ ((maximalIdeal A).map (algebraMap A (LocalCompletion A))).comap
      (algebraMap A (LocalCompletion A)) := Ideal.le_comap_map
  have hne : ((maximalIdeal A).map (algebraMap A (LocalCompletion A))).comap (algebraMap A (LocalCompletion A)) ≠ ⊤ := by
    rw [← AdicCompletion.maximalIdeal_eq_map]
    exact (Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top)
  exact ((maximalIdeal.isMaximal A).eq_of_le hne hle) ▸ maximalIdeal.isMaximal A

instance instIsLocalHomAlgebraMapCompletion : IsLocalHom (algebraMap A (LocalCompletion A)) :=
  ((IsLocalRing.local_hom_TFAE (algebraMap A (LocalCompletion A))).out 1 5).mpr comap_maximalIdeal_localCompletion

theorem faithfullyFlat_localCompletion [Module.Flat A (LocalCompletion A)] : Module.FaithfullyFlat A (LocalCompletion A) :=
  Module.FaithfullyFlat.of_flat_of_isLocalHom

theorem eq_closedPoint_of_comap_eq_maximalIdeal (P : PrimeSpectrum (LocalCompletion A))
    (h : P.asIdeal.comap (algebraMap A (LocalCompletion A)) = maximalIdeal A) : P = closedPoint (LocalCompletion A) := by
  ext1
  apply (IsLocalRing.le_maximalIdeal P.2.ne_top).antisymm
  rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_le_iff_le_comap, h]

instance instFlatSpecMapCompletion [Module.Flat A (LocalCompletion A)] : Flat (specMap A (LocalCompletion A)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact (RingHom.flat_algebraMap_iff).mpr inferInstance

instance instSurjectiveSpecMapCompletion [Module.Flat A (LocalCompletion A)] : Surjective (specMap A (LocalCompletion A)) := by
  have := faithfullyFlat_localCompletion (A := A)
  exact ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := LocalCompletion A)⟩

theorem eq_closedPoint_of_specMap_base_eq_closedPoint {P : Spec (CommRingCat.of (LocalCompletion A))}
    (h : (specMap A (LocalCompletion A)).base P = closedPoint A) : P = closedPoint (LocalCompletion A) :=
  eq_closedPoint_of_comap_eq_maximalIdeal P (congrArg PrimeSpectrum.asIdeal h)

theorem exists_isIso_comp_eq_of_isBlowupAlongIdealSheaf {X W W' : Scheme.{u}} {π : W ⟶ X} {π' : W' ⟶ X} {I : X.IdealSheafData}
    (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I) (h' : Desingularization.Blowup.IsBlowupAlongIdealSheaf π' I) : ∃ e : W ⟶ W', IsIso e ∧ e ≫ π' = π := by
  refine ⟨h'.lift π h.1, ⟨h.lift π' h'.1, ?_, ?_⟩, h'.lift_comp π h.1⟩
  · exact h.hom_ext h.1 (by simp [Desingularization.Blowup.IsBlowupAlongIdealSheaf.lift_comp]) (Category.id_comp π)
  · exact h'.hom_ext h'.1 (by simp [Desingularization.Blowup.IsBlowupAlongIdealSheaf.lift_comp]) (Category.id_comp π')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

theorem isRegularLocalRing_stalk_of_isIso {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsIso f] (y : Y)
    (h : IsRegularLocalRing (Y.presheaf.stalk y)) : IsRegularLocalRing (Z.presheaf.stalk (f.base y)) :=
  IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.symm

theorem localResolutionPropertyOfCompletion_of_descent (hCF : CompletionIsNoetherianComplete.{u}) (hRB : IsRegularStalkPullbackIff.{u}) (hRed : IsReducedPullbackOfIsRegularAlgebra.{u})
    (hID : IdealSheafDescendsAlongCompletion.{u}) : LocalResolutionPropertyOfCompletion.{u} := by
  intro A _ _ _ hreg hloc S' b J hb hred _hclosed hsing
  have : IsNoetherianRing (LocalCompletion A) := (hCF A).1
  have : Module.Flat A (LocalCompletion A) := hreg.1
  have : LocallyOfFiniteType b := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
  have : IsLocallyNoetherian S' := LocallyOfFiniteType.isLocallyNoetherian b
  set c := specMap A (LocalCompletion A) with hc
  set X := pullback b c
  set g : X ⟶ S' := pullback.fst b c with hg
  have hX : Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd b c) (J.comap c) := BlowupFlatBaseChange.isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat hb c
  have hsingX : nonRegularLocus X = g.base ⁻¹' nonRegularLocus S' := by
    ext x
    simp only [nonRegularLocus, Set.mem_ofPred_eq, Set.mem_preimage]
    exact not_congr (hRB A (LocalCompletion A) hreg S' b x)
  have hgs : Function.Surjective g.base := (inferInstance : Surjective g).surj
  have hfib : nonRegularLocus X ⊆ (pullback.snd b c).base ⁻¹' {closedPoint (LocalCompletion A)} := by
    intro x hx
    rw [hsingX] at hx
    have h1 : b.base (g.base x) = closedPoint A := hsing hx
    have h2 : c.base ((pullback.snd b c).base x) = closedPoint A := by
      rw [← h1, hg, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    exact eq_closedPoint_of_specMap_base_eq_closedPoint h2
  obtain ⟨JX, W, π, hJX, hπ, hW⟩ := hloc X (pullback.snd b c) (J.comap c) hX
    (hRed A (LocalCompletion A) hreg S' b hred)
    (by rw [hsingX]; exact _hclosed.preimage g.continuous) hfib
  obtain ⟨J₀, hJ₀⟩ := hID A S' b JX (hJX.trans hfib)
  obtain ⟨W', π', hπ'⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf S' J₀
  have h2 : Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd π' g) JX := by
    rw [← hJ₀]; exact BlowupFlatBaseChange.isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat hπ' g
  obtain ⟨e, he, -⟩ := exists_isIso_comp_eq_of_isBlowupAlongIdealSheaf hπ h2
  refine ⟨J₀, W', π', ?_, hπ', ?_⟩
  · intro z hz
    obtain ⟨x, rfl⟩ := hgs z
    have hx : x ∈ (JX.support : Set X) := by
      rw [← hJ₀, Scheme.IdealSheafData.support_comap]; exact hz
    have := hJX hx
    rw [hsingX] at this
    exact this
  · have : LocallyOfFiniteType π' := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hπ'
    let φ : W ⟶ pullback (π' ≫ b) c := e ≫ (pullbackRightPullbackFstIso b c π').hom
    have : IsIso φ := by have := he; dsimp only [φ]; infer_instance
    intro w
    obtain ⟨t, rfl⟩ := (inferInstance : Surjective (pullback.fst (π' ≫ b) c)).surj w
    have ht : IsRegularLocalRing ((pullback (π' ≫ b) c).presheaf.stalk t) := by
      have := isRegularLocalRing_stalk_of_isIso φ ((inv φ).base t) (hW _)
      rwa [← Scheme.Hom.comp_apply, IsIso.inv_hom_id] at this
    exact (hRB A (LocalCompletion A) hreg W' (π' ≫ b) t).mp ht

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
