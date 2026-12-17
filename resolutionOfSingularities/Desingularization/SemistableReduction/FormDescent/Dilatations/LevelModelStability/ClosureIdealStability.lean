import Desingularization.SemistableReduction.ResidueCharP.Dilatations.FrameResolution
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ClosureOfGoodIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.StableIdealNorm
import Desingularization.SemistableReduction.FormDescent.Dilatations.StarsOfLevelModelStrata
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ClosureIdealCoherence
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.GoodPointLifts
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.ToricRefinementStrictness
import Desingularization.SemistableReduction.FormDescent.Dilatations.GoodLocusModelStars
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk]

theorem closureIdealCoherentStable_of_levelModelStrictStability (g : RankOneBase kk) (hNL : NormalizedBlowupAtEveryLevel g) (hK : LevelModelStrictStability g) : ClosureIdealCoherentStable g := by
  intro A L φs 𝔰 hL hG hs ξ hξ
  have hN := hNL L
  have hW : IsSeparatedVariety (levelModel A L 𝔰) := (hN.var hL.var hs.mod.idl).1
  have hξX : ξ ∈ L.formSpace A.variety := hξ.1.1
  have hξN : ξ ∈ levelModel A L 𝔰 :=
    (hN.of_princ hL.var hs.mod.idl hξX).2
      ⟨1, eq_span_one_of_one_mem_of_isSeparatedVariety hL.var hs.mod.idl hξX (hs.one ξ hξ.1)⟩
  obtain ⟨hK1, hK2, -⟩ := hK A L 𝔰 hL hs.mod
  refine ⟨⟨subset_rfl, fun R hR => ?_⟩, isCoherentIdealSheaf_closureIdeal_of_subset_levelModel A hN hL hs.mod subset_rfl hξN hξ.2.1,
    ⟨1, fun S _ => by rw [pow_one]; exact uniformizerForm_mem_cl_of_vertical hξ.2.1 S⟩, ?_⟩
  · obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := hW
    have hR' := hR
    rw [hX] at hR'
    simp only [Set.mem_iUnion] at hR'
    obtain ⟨affineChart, hA0, hRA⟩ := hR'
    refine ⟨affineChart, hch affineChart hA0, hRA, ?_⟩
    rw [hX]
    exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA0
  · intro S hS p hp f hf d
    obtain ⟨hfS, hfξ⟩ := hf
    obtain ⟨c, hc, e⟩ := hK1 S hS p hp f hfS d
    by_cases hle : S ≤ ξ
    · have hpξ : IsPresentationAt A L ξ p :=
        hp.imp id (fun ⟨m, hm, i, h1, h2⟩ => ⟨m, hm, i, h1, h2.trans hle⟩)
      have hst : IsStrictlyStable A L {ξ} (fun _ => nonunitsIn ξ) :=
        hK2 {ξ} (fun _ => nonunitsIn ξ) (Set.singleton_subset_iff.2 hξN)
          (by rintro S rfl; exact hξ.2.2)
      obtain ⟨c', hc', e'⟩ := hst ξ rfl p hpξ f (hfξ hle) d
      have hcc : c = c' := L.incl.injective (e.trans e'.symm)
      exact ⟨c, ⟨hc, fun _ => hcc ▸ hc'⟩, e⟩
    · exact ⟨c, ⟨hc, fun h => absurd h hle⟩, e⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
