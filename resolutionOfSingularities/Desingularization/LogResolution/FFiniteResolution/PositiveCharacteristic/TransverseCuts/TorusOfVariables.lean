import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.TorusPresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.CubeExpansion
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
universe u

theorem torusCarriedAndCubeTorusOfVariables {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hT : TorusPresentationProperties k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) : TorusCarriedAndCubeTorusOfVariables k := by
  refine ⟨of_isTorusPresentation_of_isLocalSubalgebra hT, ?_⟩
  intro A B i ι _ v N s e η' C' hc hK
  have hV : IsPureTranscendentalBy i (fun a => v (e a)) := by
    refine ⟨hc.indep.comp e e.injective, ?_⟩
    rw [show Set.range (fun a => v (e a)) = Set.range v from e.surjective.range_comp v]
    exact hc.gen
  obtain ⟨τ₁, -, hE1⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties.exists_isExtensionFixing_and_localPresentation hSA hPowerSeriesHomExt hV).1 A.c.tor.τ A.c.tor.id0
  have hk1 : C'.PreservesRingAndMonomials τ₁ := hK.1 A.c.tor (List.mem_singleton_self _) τ₁ hE1
  choose T hT using fun b => Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations.exists_isTorusOfVariable hPowerSeriesHomExt hV b
  have hkT : ∀ b, C'.PreservesRingAndMonomials (T b) := fun b => hK.2 b (T b) (hT b)
  obtain ⟨E, hE⟩ := exists_equiv_expansion_eq_compExpansion_of_isCube hSA hPowerSeriesHomExt A B i ι v N s e hc τ₁ hE1 T hT
  refine ⟨fun f hf d => ?_, fun l => ?_⟩
  · rw [hE, Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.coeff_rename_equiv]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.preserves_compExpansion hk1.1 (productHom_mapsTo hSA s T fun b => (hkT b).1) f hf _
  · obtain ⟨u, hu, hu1, he⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.isUnitMultiple_compExpansion τ₁ (iteratedCompExpansionHom hSA s T) hk1.1 (hk1.2 l)
      (isUnitMultiple_productHom hSA s T (fun b => (hkT b).1) fun b => (hkT b).2 l)
    refine ⟨rename E u, fun d => ?_, ?_, ?_⟩
    · rw [Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming.coeff_rename_equiv]
      exact hu _
    · rw [constantCoeff_rename]
      exact hu1
    · rw [hE, he, map_mul, rename_C]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
