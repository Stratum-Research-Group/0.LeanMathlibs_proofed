import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.IdealNormSupremum
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSemistableBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isStable_unitIdeal (H : StandingHypotheses vk) (A : LocalizedFrame vk) : A.IsStableIdeal A.unitIdeal := by
  have so := H.so A.K A.j A.F A.c
  have := (so.2 _ _ so.1 so.1).2.2 0
  rwa [idealPow_zero] at this

theorem pullback_self_of_isCoherentIdealSheaf (hI : IdealSheafProperties vk) (A : LocalizedFrame vk) {J : IdealSheaf vk A.K} (hJ : IsCoherentIdealSheaf A.variety J) {R} (hR : R ∈ A.variety) :
    pullback A.variety J R = J R := hI.pull_self A.F.var hJ hR

theorem isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal (hI : IdealSheafProperties vk) (A : LocalizedFrame vk) {J : IdealSheaf vk A.K} (hJ : A.F.IsAdmissibleIdeal A.variety J) : IsCosupportedIn A.variety J A.F.π := by
  intro R hR
  rw [← pullback_self_of_isCoherentIdealSheaf hI A A.F.idl hR]
  exact hJ.2.2 R hR

theorem isCoherentIdealSheaf_unitIdeal (A : LocalizedFrame vk) : IsCoherentIdealSheaf A.variety A.unitIdeal := isAdmissibleIdeal_top.1

theorem exp_neg_one_pos_and_lt_half : 0 < Real.exp (-1) ∧ Real.exp (-1) < 1 / 2 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by norm_num) (by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))])

theorem idealNorm_unitIdeal_le_one (hPt : ValuationPointProperties vk) (A : LocalizedFrame vk) {w : A.Point} (hw : ∃ R ∈ A.variety, w.HasCenter R) : idealNorm A.variety A.unitIdeal w ≤ 1 :=
  (hPt.norm_ops A.F.var (isCoherentIdealSheaf_unitIdeal A) (isCoherentIdealSheaf_unitIdeal A) hw).2.2.2.2.2.1

theorem one_notMem_of_idealNorm_lt_one (hPt : ValuationPointProperties vk) (A : LocalizedFrame vk) {J : IdealSheaf vk A.K} (hJ : IsCoherentIdealSheaf A.variety J) {w : A.Point} {R} (hR : R ∈ A.variety)
    (c : w.HasCenter R) (h : idealNorm A.variety J w < 1) : (1 : A.K) ∉ J R := fun h1 =>
  (ne_of_lt h) ((hPt.norm_ops A.F.var hJ hJ ⟨R, hR, c⟩).2.2.2.2.2.2 R hR c |>.2 h1)

theorem exists_isStable_near_unitIdeal_of_idealNorm_le (H : StandingHypotheses vk) (hS : PrincipalizationRelationProperties vk) (hPt : ValuationPointProperties vk) (hI : IdealSheafProperties vk) (A : LocalizedFrame vk) (J σ : IdealSheaf vk A.K) (hE : A.ExtendsEquivalenceOnSector)
    (hJ : A.IsStableIdeal J) (hσ : IsStablePrincipalIdeal A σ) (hg : ∀ R ∈ A.variety, (1 : A.K) ∉ σ R → HasLogCoordinates A.F.π R ∧ IsPrincipalAt J R) :
    ∃ I, A.IsStableIdeal I ∧ (∀ w ∈ A.F.normalizedTube, A.BoundsIdealAt I J w) ∧
      ∀ w ∈ A.F.normalizedTube, idealNorm A.variety σ w ≤ Real.exp (-1) * idealNorm A.variety A.unitIdeal w → HasNormalizedTubeNeighborhood A.F (A.EquivalentAt I A.unitIdeal) w := by
  have h1 := isStable_unitIdeal H A
  obtain ⟨I, hIst, hsee, heq⟩ := hE J σ A.unitIdeal A.unitIdeal (Real.exp (-1)) (1 / 2) hJ hσ.1 h1 h1 exp_neg_one_pos_and_lt_half.1
    exp_neg_one_pos_and_lt_half.2 (by
      intro w hw hle
      refine ⟨{w' | idealNorm A.variety σ w' < 1},
        @Continuous.isOpen_preimage _ _ A.F.normTopology _ _ (continuous_idealNorm A.F hσ.1.1.1 (isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal hI A hσ.1.1)) _ isOpen_Iio, ?_, ?_⟩
      · show idealNorm A.variety σ w < 1
        have := idealNorm_unitIdeal_le_one hPt A hw.1.2.2
        linarith
      · rintro w' ⟨hlt, hw'⟩
        obtain ⟨R, hR, c⟩ := hw'.1.2.2
        obtain ⟨gR, pJ⟩ := hg R hR (one_notMem_of_idealNorm_lt_one hPt A hσ.1.1.1 hR c hlt)
        have S := fun I' J' (a : A.IsStableIdeal I') (b : A.IsStableIdeal J') => hS A w' hw' A.unitIdeal I' J' h1 a b
        have hn : normalizedBlowup A.variety A.unitIdeal = A.variety := (S A.unitIdeal A.unitIdeal h1 h1).2.2.2.2.2.2.2
        have cn : IsCenterOnModel A.F A.unitIdeal w' R := ⟨hn ▸ hR, c⟩
        have gd : HasLogCoordinates A.boundaryIdeal R := (hasLogCoordinates_congr (pullback_self_of_isCoherentIdealSheaf hI A A.F.idl hR)).2 gR
        have see : ∀ J', A.IsStableIdeal J' → IsPrincipalAt J' R → A.BoundsIdealAt A.unitIdeal J' w' := fun J' hJ' p =>
          (S A.unitIdeal J' h1 hJ').2.2.2.1 R cn gd (by rw [IsPrincipalAt, pullback_self_of_isCoherentIdealSheaf hI A hJ'.1.1 hR]; exact p)
        exact ⟨see J hJ pJ, see σ hσ.1 (hσ.2 R hR), see A.unitIdeal h1 ⟨1, (span_one R).symm⟩⟩)
  exact ⟨I, hIst, hsee, fun w hw h => heq w hw h⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSemistableBlowup
