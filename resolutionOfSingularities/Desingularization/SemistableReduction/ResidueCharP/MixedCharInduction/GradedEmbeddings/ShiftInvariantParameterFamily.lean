import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamilyForHahnGround
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StartOverField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftRadiusAndMultiLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartPolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ThetaCoordinate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselizationImage
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionLaws
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianActionSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussTupleMul
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionInverse
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.IsometricShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ParameterFamilyExtension
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdjoinParams
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdjoinTranscendenceDegree
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartShiftFixingTranscendentals
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
universe u

namespace HenselianShiftAction
variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)]
  [CompleteSpace (OfResidueField κ)]

theorem exists_parameterFamily_fixing_shiftInvariants (hBig : IsLargeExtension k (OfResidueField κ)) (hHenselizationIsImmediateField : HenselianValuations.HenselizationIsImmediateField k (OfResidueField κ) (normValuation (OfResidueField κ)))
    (hHF : ValuationChartsAndHenselization.HenselizationProperties k (OfResidueField κ) (normValuation (OfResidueField κ))) (hPS : ValuationCharts.ExistsUniquePointWithCoordinates k (OfResidueField κ) (normValuation (OfResidueField κ)))
    {K : IntermediateField k (OfResidueField κ)} (Ch : ValuationChart (normValuation (OfResidueField κ)) K) (j : Fin Ch.c)
    {θ : OfResidueField κ} {G : Polynomial (OfResidueField κ)} (hstd : Ch.IsStandardEtalePresentation θ G)
    {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r < 1) (hgood : ShiftDiscInSameGradedClass Ch j r)
    (hne : ∀ P b Q, PreservesValuation (normValuation (OfResidueField κ)) P → IsGaussTuple (normValuation (OfResidueField κ)) P ![b] (fun _ => r) →
      IsChartTranslate Ch j P b Q → ¬ IsClose P Q)
    {N : ℕ} (a : Fin N → OfResidueField κ) (j₀ : Fin N) (ha : IsGaussTuple (normValuation (OfResidueField κ)) K.val a 1)
    {u : OfResidueField κ} (hu : IsGaussTuple (normValuation (OfResidueField κ)) (adjoinParams K a).val ![u] (fun _ => r))
    (hfin : Algebra.trdeg k (adjoinParams (K ⊔ k⟮u⟯) a) < Cardinal.aleph0)
    (hfin' : Algebra.trdeg k (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) < Cardinal.aleph0)
    (K' : IntermediateField k (OfResidueField κ)) (hK' : K' = K ⊔ k⟮u⟯) :
    ∃ Φ : ParameterFamily K' a, Nonempty (EntireAdditiveLetterData Φ j₀) ∧ Φ.HasGroupLaw ∧ Φ.ActsTriviallyOnGraded ∧ Φ.g u = u ∧
      ∀ x ∈ K, (∀ (P Q : K →ₐ[k] OfResidueField κ) (b : OfResidueField κ), PreservesValuation (normValuation _) P → ‖b‖ < 1 →
        IsChartTranslate Ch j P b Q → HasSameLeadingTerms P Q → ∀ f : K, (f : OfResidueField κ) = x → Q f = P f) → Φ.g x = x := by
  subst hK'
  obtain ⟨Φ, hD, hgrp, hgtr, hgu, -, hgK⟩ := exists_parameterFamily_extending_shiftAction hBig hHenselizationIsImmediateField hHF hPS henselianFunction_properties Ch j hstd
    hr0 hr1 hgood hne a j₀ ha hu hfin hfin'
  refine ⟨Φ, ⟨hD⟩, hgrp, hgtr, hgu, fun x hx hfix => ?_⟩
  have H : StandingHypotheses Ch j r u := ⟨hgood, isGaussTuple_of_le (le_adjoinParams K a) hu, hr0, hr1, hPS⟩
  have haj : ‖a j₀‖ = 1 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ha.1 j₀)
    simpa [normValuation_apply] using this
  have hs : ‖(1 : OfResidueField κ) * a j₀‖ ≤ 1 := by rw [one_mul, haj]
  have hsh := (shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms (C := Ch) (j := j) (r := r) H isIsometricPoint_val hs).1.1
  have hb : ‖(K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val ⟨u, mem_sup_adjoin_simple u⟩ * (1 * a j₀)‖ < 1 := by
    rw [norm_mul, one_mul, haj, mul_one]
    change ‖u‖ < 1
    rw [norm_generator H (e := 1) (Or.inl rfl)]; exact_mod_cast hr1
  have hOv : PreservesValuation (normValuation (OfResidueField κ)) (((K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val).comp
      (IntermediateField.inclusion (le_sup_adjoin_simple u))) := over_normValuation_iff.2 fun f => by
    simp [IntermediateField.coe_inclusion]
  have hsg := hasSameLeadingTerms_comp_inclusion (le_sup_adjoin_simple u) (shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms (C := Ch) (j := j) (r := r) H isIsometricPoint_val hs).2
  have h1 := hfix _ _ _ hOv hb hsh hsg ⟨x, hx⟩ rfl
  simp only [AlgHom.comp_apply] at h1
  have e : IntermediateField.inclusion (le_sup_adjoin_simple u) (⟨x, hx⟩ : K) =
      (⟨x, le_sup_adjoin_simple u hx⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) :=
    Subtype.ext (by simp [IntermediateField.coe_inclusion])
  rw [e] at h1
  have h2 := hgK ⟨x, le_sup_adjoin_simple u hx⟩
  rw [h1] at h2
  exact h2

end HenselianShiftAction
theorem existsStartOverField_of_radius_of_chartShift (hA : ExistsShiftRadius.{u}) (hF : ExistsChartShiftFixingTranscendentals.{u}) (hIsLargeAndComplete : IsLargeAndComplete.{u}) : PushedValuation.ExistsStartOverField.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH K₀ jT T hK₀ hTG hT0 hBaseMonomialUniformization K hKeq hValuedFunctionField hLocalUniformizationLarge hFull hPos N a j₀ ha M hM hMfin
  have : IsAlgClosed (OfResidueField κ) := ofResidueFieldIsAlgClosed κ
  obtain ⟨hBig, hComp⟩ := hIsLargeAndComplete kk gr κ p hrk hH
  have : IsAlgClosed gr.Eb := hBig.ground.1
  obtain ⟨C, j, hfix⟩ := hF kk gr κ p hrk hH K₀ jT T hK₀ hTG hT0 hBaseMonomialUniformization K hKeq hValuedFunctionField hLocalUniformizationLarge hFull hPos
  obtain ⟨r, hr0, hr1, hgood, hne⟩ := hA kk gr κ p hrk hH K hValuedFunctionField hLocalUniformizationLarge hFull C j
  have hg : ValuationCharts.GroundFields.IsGround gr.Eb (OfResidueField κ) (normValuation (OfResidueField κ)) := hBig.ground
  have hw : HenselianValuations.IsAdmissibleBase gr.Eb (OfResidueField κ) (normValuation (OfResidueField κ)) := Or.inr hBig.ground
  obtain ⟨θ, G, hstd⟩ := (ValuationCharts.GroundFields.chartHasStandardPresentation hg K C).2
  have hPS := ValuationCharts.GroundFields.existsUniquePointWithCoordinates_of_isGround hg
  have hHenselizationIsImmediateField := HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField hw
  have hHF := HenselizationConjugation.AdmissibleBase.henselizationProperties_of_isAdmissibleBase p hw
  have hK : Algebra.EssFiniteType gr.Eb K := hValuedFunctionField.1
  obtain ⟨b, hb⟩ := hBig.gauss M hMfin 1 (fun _ => r) (fun _ => hr0)
  have hbu : b = ![b 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [hbu] at hb
  set u := b 0
  have hu := HenselianShiftAction.isGaussTuple_of_le hM hb
  have hfin' : Algebra.trdeg gr.Eb (K ⊔ gr.Eb⟮u⟯ : IntermediateField gr.Eb (OfResidueField κ)) < Cardinal.aleph0 :=
    HenselianShiftAction.trdeg_sup_adjoin_lt_countable hK {u} (finite_singleton u)
  have hfin : Algebra.trdeg gr.Eb (adjoinParams (K ⊔ gr.Eb⟮u⟯) a) < Cardinal.aleph0 :=
    HenselianShiftAction.trdeg_sup_adjoin_lt_countable (HenselianShiftAction.essFiniteType_sup_adjoin_of_finite hK {u} (finite_singleton u)) _ (finite_range a)
  have hK' : adjoinParams K ![u] = K ⊔ gr.Eb⟮u⟯ := by
    have : range (![u] : Fin 1 → OfResidueField κ) = {u} := by
      ext x; simp
    simp only [adjoinParams, this]
  obtain ⟨Φ, hD, hgrp, hgtr, hgu, hfixg⟩ := HenselianShiftAction.exists_parameterFamily_fixing_shiftInvariants hBig hHenselizationIsImmediateField hHF hPS C j hstd hr0 hr1
    hgood hne a j₀ ha hu hfin hfin' (adjoinParams K ![u]) hK'
  have hTK : ∀ i, T i ∈ K := fun i => by
    rw [hKeq]
    exact (le_sup_right : adjoin gr.Eb (range T) ≤ adjoinParams K₀ T) (subset_adjoin gr.Eb _ ⟨i, rfl⟩)
  refine ⟨u, r, hr0, hr1, ?_, Φ, hD, hgrp, hgtr, hgu, fun i =>
    hfixg (T i) (hTK i) fun P Q b hP hb' hsh hsg f hf => hfix P Q b hP hb' hsh hsg i f hf⟩
  convert hb using 2 with i
  rw [Subsingleton.elim i 0]
  rfl

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
