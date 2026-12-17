import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.VanishingIdealSnc
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationAtUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

theorem point_le_of_specializes (M : FunctionFieldModel S k K) {x y : S} (h : y ⤳ x) : M.point x ≤ M.point y := by
  apply Algebra.adjoin_le
  rintro _ ⟨a, rfl⟩
  have e : (stalkToFunctionField x).hom a = (stalkToFunctionField y).hom ((S.presheaf.stalkSpecializes h).hom a) := by
    rw [← CommRingCat.comp_apply, stalkToFunctionField, stalkToFunctionField, TopCat.Presheaf.stalkSpecializes_comp]
  show M.φ ((stalkToFunctionField x).hom a) ∈ M.point y
  rw [e]
  exact Algebra.subset_adjoin ⟨_, rfl⟩

variable [FaithfulSMul k K]

theorem pullback_idealOfSheaf_mono {S' : Scheme.{u}} [IsIntegral S'] (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (ν : S' ⟶ S)
    (hdom : ∀ w, Dominates (M'.point w) (M.point (ν.base w))) (I : S.IdealSheafData) {w w' : S'}
    (hle : M'.point w ≤ M'.point w') : pullback M.pointSpace (M.idealOfSheaf I) (M'.point w) ⊆ pullback M.pointSpace (M.idealOfSheaf I) (M'.point w') := by
  have hsp : w' ⤳ w := specializes_of_point_le M' w w' hle
  have hsp' : ν.base w' ⤳ ν.base w := hsp.map ν.base.hom.continuous
  obtain ⟨V, hV⟩ := LogRegularFrames.exists_affineOpens_mem (ν.base w)
  have hV' : ν.base w' ∈ (V : S.Opens) := hsp'.mem_open V.1.isOpen hV
  rw [StrictNormalCrossings.pullback_idealOfSheaf_eq_spanIn M M' ν w (hdom w) I V hV, StrictNormalCrossings.pullback_idealOfSheaf_eq_spanIn M M' ν w' (hdom w') I V hV']
  exact spanIn_mono_subalgebra hle
end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer
