import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.TorusExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.TorusPresentationRenaming
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IteratedExpansion
universe u

theorem torusExpansionProperties_of_coeffSpanProperties {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hT : TorusPresentationProperties vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) : TorusOfCubeIsProduct vk := by
  refine ⟨torusExpansion_of_homogeneous_le_local hT, ?_⟩
  intro A B i ι _ v N s e η' C' hc hK
  have hV : IsPurelyTranscendentalBy i (fun a => v (e a)) :=
    ⟨hc.indep.comp e e.injective, by
      rw [show Set.range (fun a => v (e a)) = Set.range v from e.surjective.range_comp v]
      exact hc.gen⟩
  obtain ⟨τ₁, -, h2, h3⟩ := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties.exists_isDeformationMap_fixing_vars hPowerSeriesExtensionProperties hV A.c.tor.τ A.c.tor.id0
  have hE1 : IsExtensionFixing i (fun a => v (e a)) A.c.tor.τ τ₁ :=
    ⟨fun f d => by rw [h2, coeff_map]; rfl, h3⟩
  have hk1 : C'.PreservesCoordinates τ₁ := hK.1 A.c.tor (List.mem_singleton_self _) τ₁ hE1
  choose T hTT using fun b => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing.exists_isVariableTorus hPowerSeriesExtensionProperties hV b
  have hkT : ∀ b, C'.PreservesCoordinates (T b) := fun b => hK.2 b (T b) (hTT b)
  obtain ⟨E, hE⟩ := exists_equiv_torusPresentation_eq_rename hSA hPowerSeriesExtensionProperties A B i ι v N s e hc τ₁ hE1 T hTT
  have hsc : ∀ x : B.K, ScalesByUnit (C'.R : Set B.K) τ₁ x → (∀ b, ScalesByUnit (C'.R : Set B.K) (T b) x) →
      ScalesByUnit (C'.R : Set B.K) B.c.tor.τ x := by
    intro x h1 hb
    obtain ⟨u, hu, hu1, he⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.composeExpansions_multipliesByUnit τ₁ (iteratedComposeExpansions hSA s T) hk1.1 h1
      (scalesByUnit_iteratedComposeExpansions hSA s T (fun b => (hkT b).1) hb)
    exact ⟨rename E u, fun d => by rw [Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RenameVariables.coeff_rename_equiv]; exact hu _,
      by rw [constantCoeff_rename]; exact hu1, by rw [hE, he, map_mul, rename_C]⟩
  refine ⟨fun f hf d => ?_, fun l => hsc _ (hk1.2.1 l) fun b => (hkT b).2.1 l,
    fun l => hsc _ (hk1.2.2 l) fun b => (hkT b).2.2 l⟩
  rw [hE, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RenameVariables.coeff_rename_equiv]
  exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.mapsCoeffsInto_composeExpansions_of_mapsCoeffsInto hk1.1 (mapsCoeffsInto_iteratedExpansion hSA s T fun b => (hkT b).1) f hf _

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
