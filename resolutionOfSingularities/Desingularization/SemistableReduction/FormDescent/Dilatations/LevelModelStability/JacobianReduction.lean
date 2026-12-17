import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GoodBlowupPrincipal
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.BoundaryIdealUnit
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.IdealNormPullback
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u

theorem jacobianStep_of_standingHypotheses {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (H : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StandingHypotheses g.vE) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE)
    (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE) (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties g.vE) (hPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties g.vE) (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE)
    (hS : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties g.vE) (hLS : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsMonomialBlowupOnGoodLocus g.vE) : ExistsStableIdealBlowupGoodPrincipal g := by
  intro B J' hE hJ
  have h1 := ExistsSemistableBlowup.isStable_unitIdeal H B
  have hP1 : IsStablePrincipalIdeal B B.unitIdeal := ⟨h1, fun R _ => ⟨1, (span_one R).symm⟩⟩
  obtain ⟨I, hIst, hsee, -⟩ := ExistsSemistableBlowup.exists_isStable_near_unitIdeal_of_idealNorm_le H hS hPt hI B J' B.unitIdeal hE hJ hP1 (fun R _ h => absurd R.one_mem h)
  obtain ⟨I₁, hI₁, -, hLS1⟩ := hLS B I J' hIst hJ
  have hv := hN.var B.F.var hI₁.1.1
  refine ⟨I₁, hI₁, hv.1, fun R hR => ?_⟩
  have hmod : B.F.IsAdmissibleBlowup (normalizedBlowup B.variety I₁) := ⟨I₁, hI₁.1, rfl⟩
  obtain ⟨R₀, hR₀, hd⟩ := hv.2.1.1 R hR
  have hRl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := ChartsWhenGaussPointHasSupport.isLocalSubalgebra_of_mem hB hV hv.1 hR
  have eπ : B.boundaryIdeal R = groundConstantIdealOnBase g B.K R := by
    show pullback B.F.X B.F.π R = _
    rw [hI.pull_at B.F.var hR₀ hRl hd, RestrictedLocalization.boundaryIdeal_eq_groundConstantIdealOnBase B R₀ hR₀]
    exact ChartsWhenGaussPointHasSupport.span_span_of_le hd.1 _
  have key : HasLogCoordinates B.boundaryIdeal R ∧ IsPrincipalAt (pullback B.variety J') R := by
    by_cases h1π : (1 : B.K) ∈ B.boundaryIdeal R
    · obtain ⟨hRX, hπ⟩ := ((hM.var hmod).2.2.2.2.2 R).1 ⟨hR, h1π⟩
      refine ⟨(ExistsSemistableBlowup.hasLogCoordinates_congr (ExistsSemistableBlowup.pullback_self_of_isCoherentIdealSheaf hI B B.F.idl hRX)).2 (B.F.reg R hRX hπ), ?_⟩
      rw [IsPrincipalAt, ExistsSemistableBlowup.pullback_self_of_isCoherentIdealSheaf hI B hJ.1.1 hRX]
      exact ⟨1, ExistsSemistableBlowup.eq_spanIn_one_of_one_mem_boundaryIdeal B hJ.1 hRX h1π⟩
    · obtain ⟨w, hwL, -, c⟩ := ((hM.surj hmod hR).2 h1π)
      have s1 : B.BoundsIdealAt I B.unitIdeal w := (hS B w hwL I I J' hIst hIst hJ).2.1 (hsee w hwL)
      have e1 : B.EquivalentAt I₁ I w := (hLS1 w hwL).1 s1
      have s2 : B.BoundsIdealAt I₁ B.unitIdeal w := (hS B w hwL I₁ I B.unitIdeal hI₁ hIst h1).1 e1.1 s1
      obtain ⟨R₂, ⟨h₂, c₂⟩, gd⟩ := (hS B w hwL I₁ I₁ B.unitIdeal hI₁ hI₁ h1).2.2.1 s2
      obtain ⟨R₃, ⟨h₃, c₃⟩, p⟩ := (hLS1 w hwL).2 (hsee w hwL)
      obtain rfl := hPt.cen_uniq hv.1 hR h₂ c c₂
      obtain rfl := hPt.cen_uniq hv.1 hR h₃ c c₃
      exact ⟨gd, p⟩
  exact ⟨(ExistsSemistableBlowup.hasLogCoordinates_congr eπ).1 key.1, key.2⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
