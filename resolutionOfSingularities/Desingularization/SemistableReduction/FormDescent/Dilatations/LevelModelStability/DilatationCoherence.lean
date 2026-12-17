import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ArtinReesIdeals
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ClosureIdealOnCharts
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CenterIdealOffBoundary
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatationSumIdeal
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.MonomialIdealGenerators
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
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
open Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem dilatationCoherence_of_idealSheafProperties [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hNo : IsNoetherianRingChartsAtLevels.{u}) (hV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hN : NormalizedBlowupAtEveryLevel g)
    (hI : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) (hR : PreimageIntegralClosureGood g) (hAu : StableBoundaryPowMulIntegralClosure kk) : ArtinReesUnitIdeal g := by
  intro X D _ hX s d
  have hJ := isCoherentIdealSheaf_baseIdeal hR hAu hX s d
  have h1 : IsCoherentIdealSheaf X.Y Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal := ((hI X.L.toDiscreteSubfieldOver).ops hJ hJ).2.2.2.2
  obtain ⟨c, hc⟩ := exists_idealPow_add_mul_mem_closureIdeal (isNoetherianRing_of_isAffineChart (X := X) hNo) (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.isSeparatedVariety_of_verticalSetting hV hN hX.set) hX.isLocalSubalgebra_centerAlgebra hJ h1 (x := 1) (by
    intro R _ hRξ _ f hf hfx
    rw [div_one] at hfx
    exact subset_span ⟨f, ⟨hf, fun _ => hfx⟩, 1, one_mem R, (mul_one f).symm⟩)
  exact ⟨c, fun R hR hRξ n f hf hfx => hc R hR hRξ n f hf hfx⟩

theorem dilatationCoherence_of_monomialIdealsCoherentStable [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hNo : IsNoetherianRingChartsAtLevels.{u}) (hV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hN : NormalizedBlowupAtEveryLevel g)
    (hR : PreimageIntegralClosureGood g) (hAu : StableBoundaryPowMulIntegralClosure kk) (hH : MonomialIdealsCoherentStable g) (hK : MemMulIdealOfJZeroEqTop g) : ArtinReesHIdeal g := by
  intro X D hD hX s d hs
  have hJ := isCoherentIdealSheaf_baseIdeal hR hAu hX s d
  have ex : ∀ x ∈ D.monomialList, ∃ c : ℕ, ∀ R ∈ X.Y, R ≤ X.ξ → ArtinReesAt X s d c (monomialMultipleIdeal X.L X.ξ x) x R := by
    intro x hx
    have hM := (hH X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set x (hD.monomialList_subset_monomialsAtPoint x hx)).1
    obtain ⟨c, hc⟩ := exists_idealPow_add_mul_mem_closureIdeal (isNoetherianRing_of_isAffineChart (X := X) hNo) (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.isSeparatedVariety_of_verticalSetting hV hN hX.set) hX.isLocalSubalgebra_centerAlgebra hJ hM (hK X D hD hX s d hs x hx)
    exact ⟨c, fun R hR hRξ n f hf hfx => hc R hR hRξ n f hf hfx⟩
  classical
  choose! cx hcx using ex
  refine ⟨(D.monomialList.map cx).foldr max 0, fun x hx R hR hRξ n f hf hfx => ?_⟩
  have hle : cx x ≤ (D.monomialList.map cx).foldr max 0 := le_foldr_max_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
  rw [ht, show n + (cx x + t) = n + t + cx x by omega] at hf
  have h1 := hcx x hx R hR hRξ (n + t) f hf hfx
  have hP : Submodule.span R (X.baseIdeal s d R) ≤ 1 := span_le_one_of_subset fun f hf => hf.1
  have hpow : idealPow (X.baseIdeal s d) (n + t) R ⊆ idealPow (X.baseIdeal s d) n R := by
    intro y hy
    have hy' : y ∈ Submodule.span R (X.baseIdeal s d R) ^ n * Submodule.span R (X.baseIdeal s d R) ^ t := by rw [← pow_add]; exact hy
    have := (Submodule.mul_le.2 fun a ha b hb => by
      have := Submodule.mul_mem_mul ha (pow_le_one' hP t hb); rwa [mul_one] at this) hy'
    exact this
  unfold idealMul Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at h1 ⊢
  refine Submodule.span_mono ?_ h1
  rintro y ⟨a, ha, b, hb, hy⟩
  exact ⟨a, hpow ha, b, hb, hy⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
