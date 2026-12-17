import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.ResolutionCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.HironakaTheorem
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.BlowupComp
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

def RegularPointIsSmoothCharZero : Prop :=
  ∀ (κ : Type u) [Field κ] [CharZero κ] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of κ))
    [LocallyOfFiniteType f] (x : X), IsRegularLocalRing (X.presheaf.stalk x) → (f.stalkMap x).hom.FormallySmooth

namespace IteratedBlowupAlongIdealSheaf

theorem isLocallyGeneratedByNonZeroDivisor_comap_top {X W : Scheme.{u}} (g : W ⟶ X) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((⊤ : X.IdealSheafData).comap g) := by
  intro w
  rw [Scheme.IdealSheafData.comap_top]
  obtain ⟨_, ⟨U, hU, rfl⟩, hw, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  refine ⟨⟨U, hU⟩, 1, hw, one_mem (nonZeroDivisors _), ?_⟩
  rw [Ideal.span_singleton_one]
  rfl

theorem isBlowupAlongIdealSheaf_id_top (X : Scheme.{u}) : Desingularization.Blowup.IsBlowupAlongIdealSheaf (𝟙 X) (⊤ : X.IdealSheafData) := by
  have h := isLocallyGeneratedByNonZeroDivisor_comap_top (𝟙 X)
  rw [Scheme.IdealSheafData.comap_id] at h
  exact Desingularization.Blowup.isBlowupAlongIdealSheaf_id_of_isLocallyGeneratedByNonZeroDivisor _ h

theorem transitionMap_refl {X : Scheme.{u}} (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X) (i : ℕ) : s.transitionMap (le_refl i) = 𝟙 _ := by
  unfold Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.transitionMap
  have : (homOfLE (le_refl i)) = 𝟙 i := rfl
  rw [this, op_id]
  exact CategoryTheory.Functor.map_id _ _

theorem exists_isBlowupAlongIdealSheaf_projectionToBase (X : Scheme.{u}) [IsNoetherian X] (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X) (S : Set X)
    (hS : s.CentersLieOver S) : ∀ i, i ≤ s.length →
      ∃ K : X.IdealSheafData, Desingularization.Blowup.IsBlowupAlongIdealSheaf (s.projectionToBase i) K ∧ (K.support : Set X) ⊆ S := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨⊤, ?_, ?_⟩
    · have h := (isBlowupAlongIdealSheaf_id_top (s.schemeAt 0)).comp_iso_hom s.isoZero
      rw [Scheme.IdealSheafData.comap_top] at h
      unfold Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.projectionToBase
      rw [transitionMap_refl, Category.id_comp]
      simpa using h
    · simp [Scheme.IdealSheafData.support_top]
  | succ i ih =>
    intro hi
    obtain ⟨K, hK, hKS⟩ := ih (by omega)
    obtain ⟨K', hK', hK'S⟩ := blowupCompIsBlowup X (s.schemeAt i) (s.schemeAt (i + 1)) (s.projectionToBase i) (s.transitionMapSucc i) K
      (s.center i) hK (s.isBlowup i (by omega))
    refine ⟨K', ?_, ?_⟩
    · have h := s.transitionMap_comp_projectionToBase (Nat.le_succ i)
      unfold Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.transitionMapSucc at hK'
      rw [h] at hK'
      exact hK'
    · intro x hx
      rcases hK'S hx with h | ⟨y, hy, rfl⟩
      · exact hKS h
      · exact hS i (by omega) y hy

theorem exists_isBlowupAlongIdealSheaf_lastStructMap (X : Scheme.{u}) [IsNoetherian X] (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X) (S : Set X)
    (hS : s.CentersLieOver S) :
    ∃ K : X.IdealSheafData, Desingularization.Blowup.IsBlowupAlongIdealSheaf s.lastStructMap K ∧ (K.support : Set X) ⊆ S :=
  exists_isBlowupAlongIdealSheaf_projectionToBase X s S hS s.length le_rfl

end IteratedBlowupAlongIdealSheaf

theorem hironakaSingleBlowupCharZero_of_regularPointIsSmooth (hregsmooth : RegularPointIsSmoothCharZero.{u}) : HironakaSingleBlowupCharZero.{u} := by
  intro κ _ _ X f _ _ hred
  have := hred
  obtain ⟨R, hR, -, -⟩ := Desingularization.LogResolution.CharZeroEmbeddedResolution.strongResolutionOfSingularitiesCharZero.{u}
  obtain ⟨-, -, -, -, hC, hSNC⟩ := hR κ X f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := by constructor
  obtain ⟨K, hK, hKS⟩ := IteratedBlowupAlongIdealSheaf.exists_isBlowupAlongIdealSheaf_lastStructMap X (R κ X f) _ hC
  refine ⟨K, (R κ X f).lastObj, (R κ X f).lastStructMap, ?_, hK, fun y => (hSNC y).1⟩
  intro x hx hreg
  exact (hKS hx) (hregsmooth κ X f x hreg)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero
