import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegrallyClosedNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImage
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.NonzeroComaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.comap_ne_bot_of_support_subset_nowhereDense {X : Scheme.{u}} (π K : X.IdealSheafData) (hnd : IsNowhereDense (π.support : Set X))
    (hK : (K.support : Set X) ⊆ π.support) (U : X.Opens) [IsIntegral U] : K.comap U.ι ≠ ⊥ := by
  intro h
  have hg : U.ι.base (genericPoint U) ∈ (π.support : Set X) := by
    have hmem : genericPoint U ∈ ((K.comap U.ι).support : Set U) := by
      rw [h, Scheme.IdealSheafData.support_bot]; trivial
    rw [Scheme.IdealSheafData.support_comap] at hmem
    exact hK hmem
  have hU : (U : Set X) ⊆ π.support := by
    intro x hx
    by_contra hxn
    let O : U.toScheme.Opens := U.ι ⁻¹ᵁ ⟨(π.support : Set X)ᶜ, π.support.isClosed.isOpen_compl⟩
    have hxO : (⟨x, hx⟩ : U) ∈ O := hxn
    have hgm := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem (S := U.toScheme) hxO
    exact hgm hg
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  have hi : (U : Set X) ⊆ interior (closure (π.support : Set X)) :=
    interior_maximal (hU.trans subset_closure) U.isOpen
  rw [show interior (closure (π.support : Set X)) = ∅ from hnd] at hi
  exact hi x.2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.NonzeroComaps
