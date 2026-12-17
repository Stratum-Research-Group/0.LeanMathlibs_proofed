import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ComponentLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.LocalNormalCrossingsBlowupOverCompleteDVR
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ResolutionOfFrobeniusFiniteResidues
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveNormalizationFamily
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveOverBaseProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.AffineBlowupProjective
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace ClosedFiber

theorem closedFiber_comp {X S : Scheme.{u}} {A : Type u} [CommRing A] [IsLocalRing A] (ν : X ⟶ S)
    (b : S ⟶ Spec (CommRingCat.of A)) : closedFiber (ν ≫ b) = ν.base ⁻¹' closedFiber b := by
  ext x
  simp only [closedFiber, Set.mem_preimage, Scheme.Hom.comp_apply]

theorem isClosed_closedFiber {S : Scheme.{u}} {A : Type u} [CommRing A] [IsLocalRing A]
    (b : S ⟶ Spec (CommRingCat.of A)) : IsClosed (closedFiber b) :=
  (IsLocalRing.isClosed_singleton_closedPoint A).preimage b.base.hom.continuous

theorem closure_strictTransform_diff_preimage {X S : Scheme.{u}} (ν : X ⟶ S) (Z D : Set S) :
    closure (((strictTransform ν Z D : TopologicalSpace.Closeds X) : Set X) \ ν.base ⁻¹' Z) = strictTransform ν Z D := by
  apply Set.Subset.antisymm
  · exact closure_minimal Set.sdiff_subset isClosed_closure
  · show closure (ν.base ⁻¹' (D \ Z)) ⊆ closure (closure (ν.base ⁻¹' (D \ Z)) \ ν.base ⁻¹' Z)
    apply closure_mono
    intro x hx
    exact ⟨subset_closure hx, hx.2⟩

end ClosedFiber

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.ClosedFiber Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkVanishingIdeal in
theorem localLogResolutionOfComponentLogResolution : LocalLogResolutionOfComponentLogResolution.{u} := by
  intro p _ A _ _ _ hcomp _ hff hCL S b I hb hred hint m D hD hDsnc
  have hproj : IsProjectiveOver b := CohenStructureAndGRings.blowupOfAffineIsProjective A S b I hb
  have : IsNoetherian S := CohenStructureAndGRings.isNoetherianOfProjective A S b hproj
  let Z : TopologicalSpace.Closeds S := ⟨closedFiber b, isClosed_closedFiber b⟩
  have hZ : (Z : Set S) = closedFiber b := rfl
  have hsing : CohenStructureAndGRings.nonRegularLocus S ⊆ (Z : Set S) := by
    intro x hx
    by_contra hn
    exact hx (hDsnc x hn).1
  obtain ⟨ι, _, X, ν, hfin, hnorm, hpX⟩ := CohenStructureAndGRings.existsProjectiveNormalizationFamily p A hcomp hff S b hred hproj
  obtain ⟨cc, hcc, -, hcd⟩ := CohenStructureAndGRings.conductorBlowupOfNormalization S hred ι X ν hfin hnorm
  have hfib : ∀ i, closedFiber (ν i ≫ b) = (ν i).base ⁻¹' (Z : Set S) := fun i => closedFiber_comp (ν i) b
  have hsupp : ∀ i, ((cc.comap (ν i)).support : Set (X i)) ⊆ (ν i).base ⁻¹' (Z : Set S) := by
    intro i x hx
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact hsing (hcc hx)
  have hone : ∀ i, ∃ (W : Scheme.{u}) (ρ : W ⟶ X i) (MM : (X i).IdealSheafData),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ MM ∧ (MM.support : Set (X i)) ⊆ (ν i).base ⁻¹' (Z : Set S) ∧
      Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((cc.comap (ν i)).comap ρ) ∧
      IsNormalCrossingsWithStrictTransforms ρ ((ν i).base ⁻¹' (Z : Set S)) (fun j => strictTransform (ν i) (Z : Set S) (D j : Set S)) := by
    intro i
    obtain ⟨hXint, hXnorm, -⟩ := hnorm.1 i
    have hintX : interior (closedFiber (ν i ≫ b)) = ∅ := by
      rw [hfib i]
      exact interior_preimage_eq_empty_of_isNormalizationFamily S ι X ν hnorm Z hint i
    have hregX : ∀ x : X i, x ∉ closedFiber (ν i ≫ b) → IsRegularLocalRing ((X i).presheaf.stalk x) := by
      intro x hx
      rw [hfib i] at hx
      exact CohenStructureAndGRings.isRegularNormalizationStalkOfRegular S hred ι X ν hfin hnorm i x (hDsnc _ hx).1
    have hDX : ∀ j, closure (((strictTransform (ν i) (Z : Set S) (D j : Set S) : TopologicalSpace.Closeds (X i)) :
        Set (X i)) \ closedFiber (ν i ≫ b)) = strictTransform (ν i) (Z : Set S) (D j : Set S) := by
      intro j
      rw [hfib i]
      exact closure_strictTransform_diff_preimage (ν i) _ _
    have hlX : ∀ x : X i, x ∉ closedFiber (ν i ≫ b) →
        IsStrictNormalCrossingsFamilyAt (X i) (fun j => strictTransform (ν i) (Z : Set S) (D j : Set S)) x := by
      intro x hx
      rw [hfib i] at hx
      exact isStrictNormalCrossingsFamilyAt_strictTransform_of_not_mem S hred ι X ν hfin hnorm Z D i x hx (hDsnc _ hx)
    obtain ⟨J, W, ρ, hJ, hbl, hlog, hec⟩ := hCL (X i) (ν i ≫ b) hXint hXnorm (hpX i) hintX hregX m
      (fun j => strictTransform (ν i) (Z : Set S) (D j : Set S)) hDX hlX 1 (fun _ => cc.comap (ν i))
      (fun _ => by rw [hfib i]; exact hsupp i)
    rw [hfib i] at hJ hlog
    exact ⟨W, ρ, J, hbl, hJ, hec 0, hlog⟩
  choose W ρ MM hρ hMM hec hlog using hone
  obtain ⟨K, hK, hKb⟩ := hcd W ρ MM hρ hec
  refine ⟨K, ∐ W, Sigma.desc fun i => ρ i ≫ ν i, ?_, hKb,
    normalCrossingsStrictTransformsOfNormalization S ι X ν W ρ MM Z D hfin hnorm hsing (fun i => ⟨hρ i, hMM i⟩) hlog⟩
  intro y hy
  rcases hK hy with hy | hy
  · exact hsing (hcc hy)
  · obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
    exact hMM i hx

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction
