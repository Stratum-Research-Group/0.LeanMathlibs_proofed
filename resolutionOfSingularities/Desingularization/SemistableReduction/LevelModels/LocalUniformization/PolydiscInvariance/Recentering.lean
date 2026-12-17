import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TorusInvariantSetup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

attribute [local instance 10000] instAlgebraIntegerRatFunc

theorem hasCenter_of_le {η η₁ : SeminormPoint vk K} {R S : Subalgebra vk.integer K} (hSR : S ≤ R) (hη : η.HasCenter R) (hηS : η.HasCenter S)
    (hη₁ : η₁.HasCenter R) : η₁.HasCenter S := by
  refine ⟨le_trans hSR hη₁.1, fun f hf => ⟨(hη₁.2 f (hSR hf)).1, ?_⟩⟩
  have e : IsUnitIn R f ↔ IsUnitIn S f := by
    constructor
    · intro hu
      exact ExtensionFixing.isUnitIn_of_toFun_eq_one hηS hf (ExtensionFixing.toFun_eq_one_of_isUnitIn hη hu)
    · exact ExtensionFixing.isUnitIn_mono hSR
  rw [(hη₁.2 f (hSR hf)).2, e]

def recenter {η η₁ : SeminormPoint vk K} (C : FramedSemistableRing η) (h : η₁.HasCenter C.R) (hx' : ∀ a, IsUnitIn η₁.R (C.x' a)) : FramedSemistableRing η₁ :=
  { C with cen := h, x'unit := hx' }

theorem exists_isCoordinateTranslation_ratFunc (hR : SemistableChartLogCoordinates vk) (hGE : GaussExtensionProperties vk) (hAU : AdjoinVariablesPreservesCoordinateLine vk) {η η₁ : SeminormPoint vk K} {m₀ : ℝ}
    {η₁p : SeminormPoint vk (RatFunc K)} {R₁ : Subalgebra vk.integer (RatFunc K)} {R : Subalgebra vk.integer K} (hU : IsRatFuncGaussExtension η₁ m₀ η₁p R₁ R)
    (hm1 : m₀ < 1) (C : FramedSemistableRing η) (hCR : C.R ≤ R) (hη : η.HasCenter R) (hη₁ : η₁.HasCenter R) (l : C.CoordIndex)
    (α : PowerSeriesHom vk K Unit) (hax : C.IsCoordinateTranslation l α) :
    ∃ (C' : FramedSemistableRing η₁p) (l' : C'.CoordIndex) (α' : PowerSeriesHom vk (RatFunc K) Unit), C'.IsCoordinateTranslation l' α' ∧
      IsExtensionFixing (toRatFunc k K) ![RatFunc.X] α α' ∧ IsDeformationMap α' := by
  set C₁ := recenter C (hasCenter_of_le hCR hη C.cen hη₁)
    (fun a => by rw [hU.top₁]; exact ExtensionFixing.isUnitIn_top (C.x'unit a).2.1)
  have hres : IsRestriction (toRatFunc k K) η₁p η₁ := hU.gext.1
  obtain ⟨C', hr, hs, hc, hd, -, hx, hx', hy, hW⟩ := hR.adj C₁ (toRatFunc k K) ![RatFunc.X] isPurelyTranscendentalBy_toRatFunc_X hres (fun a => by
    rw [Fin.fin_one_eq_zero a]
    refine ⟨?_, ?_⟩
    · rw [hU.top]; exact ExtensionFixing.isUnitIn_top RatFunc.X_ne_zero
    · simp only [Matrix.cons_val_fin_one]; rw [hU.vX]; exact hm1)
  obtain ⟨α', hm, hext⟩ := (hGE.extM isPurelyTranscendentalBy_toRatFunc_X).1 α hax.1
  exact ⟨C', coordIndexAppendBoundary hr hs hc hd l, α', hAU C₁ C' (toRatFunc k K) ![RatFunc.X] hr hs hc hd isPurelyTranscendentalBy_toRatFunc_X hx hx' hy hW l α α' hax hext, hext, hm⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
