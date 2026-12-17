import Desingularization.SemistableReduction.SncBlowups.TorusPresentationCompatibility
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.TorusExpansion
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.SingularLocusIdeals.TorusCarriedAndCubeTorusProduct
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.torusCompatible_of_hasTorusPresentations {k : Type u} [Field k] (hT : HasTorusPresentations k) (hSA : CoeffSpanProperties k) (hDeformationExtension : DeformationExtensionProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.TorusCarriedAndCubeTorusOfVariables k := by
  refine ⟨torusCompatible_of_isTorusPresentation hT, ?_⟩
  intro A B i ι _ v N s e η' C' hc hK
  have hV : IsPureTranscendentalExtension i (fun a => v (e a)) := by
    refine ⟨hc.indep.comp e e.injective, ?_⟩
    rw [show Set.range (fun a => v (e a)) = Set.range v from e.surjective.range_comp v]
    exact hc.gen
  obtain ⟨τ₁, -, hE1⟩ := (Desingularization.SemistableReduction.CubeTranslations.GaussExtensionProperties.exists_extendsFixing_and_inducesFixing hSA hDeformationExtension hV).1 A.c.tor.τ A.c.tor.id0
  have hk1 : C'.PreservesChart τ₁ := hK.1 A.c.tor (List.mem_singleton_self _) τ₁ hE1
  choose T hT using fun b => Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation.exists_isVariableTorus hDeformationExtension hV b
  have hkT : ∀ b, C'.PreservesChart (T b) := fun b => hK.2 b (T b) (hT b)
  obtain ⟨E, hE⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.TorusCarriedAndCubeTorusProduct.exists_torus_expand_eq_rename_compExpand hSA hDeformationExtension A B i ι v N s e hc τ₁ hE1 T hT
  refine ⟨fun f hf d => ?_, fun l => ?_⟩
  · rw [hE, Desingularization.SemistableReduction.SingularLocusIdeals.Rename.coeff_rename_equiv]
    exact Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_preservesCoeffs hk1.1 (iteratedProduct_preserves hSA s T fun b => (hkT b).1) f hf _
  · obtain ⟨u, hu, hu1, he⟩ := Desingularization.SemistableReduction.BallFamilies.FlattenSeries.compExpand_mapsToUnitMultiple τ₁ (iterCompExpand hSA s T) hk1.1 (hk1.2 l)
      (mapsToUnitMultiple_iterCompExpand hSA s T (fun b => (hkT b).1) fun b => (hkT b).2 l)
    refine ⟨rename E u, fun d => ?_, ?_, ?_⟩
    · rw [Desingularization.SemistableReduction.SingularLocusIdeals.Rename.coeff_rename_equiv]
      exact hu _
    · rw [constantCoeff_rename]
      exact hu1
    · rw [hE, he, map_mul, rename_C]

end Desingularization.SemistableReduction.SingularLocusIdeals
