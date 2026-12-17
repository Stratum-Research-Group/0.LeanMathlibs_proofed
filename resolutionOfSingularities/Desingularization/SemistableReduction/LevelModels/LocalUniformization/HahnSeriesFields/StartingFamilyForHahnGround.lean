import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TranscendenceDegreeOfAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamiliesOverValuedGround
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricAlgEquivExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ChartShiftFixingParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowExtensions
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

universe u

namespace StartingAction

variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ)]
  [CompleteSpace (AbsorbingWords.RealHahnSeriesField κ)]

theorem exists_parameterFamily_aut_eq_self_of_shift_invariant (hBig : IsLargeExtension k (AbsorbingWords.RealHahnSeriesField κ)) (hHenselizationIsImmediateField : HenselianValuations.HenselizationIsImmediateField k (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ)))
    (hHF : ValuationChartsAndHenselization.HenselizationProperties k (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (hPS : ValuationCharts.ExistsUniquePointWithCoordinates k (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ)))
    {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} (Ch : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (j : Fin Ch.c)
    {θ : AbsorbingWords.RealHahnSeriesField κ} {G : Polynomial (AbsorbingWords.RealHahnSeriesField κ)} (hstd : Ch.IsStandardEtalePresentation θ G)
    {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r < 1) (hgood : IsGoodShiftRadius Ch j r)
    (hne : ∀ P b Q, PreservesValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) P → IsGaussTuple (normValuation (AbsorbingWords.RealHahnSeriesField κ)) P ![b] (fun _ => r) →
      IsCoordShift Ch j P b Q → ¬ IsClose P Q)
    {N : ℕ} (a : Fin N → AbsorbingWords.RealHahnSeriesField κ) (j₀ : Fin N) (ha : IsGaussTuple (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K.val a 1)
    {u : AbsorbingWords.RealHahnSeriesField κ} (hu : IsGaussTuple (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (adjoinParams K a).val ![u] (fun _ => r))
    (hfin : Algebra.trdeg k (adjoinParams (K ⊔ k⟮u⟯) a) < Cardinal.aleph0)
    (hfin' : Algebra.trdeg k (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) < Cardinal.aleph0)
    (K' : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)) (hK' : K' = K ⊔ k⟮u⟯) :
    ∃ Φ : ParameterFamily K' a, Nonempty (StartingFamilyData Φ j₀) ∧ Φ.HasGroupLaw ∧ Φ.ActsTriviallyOnGraded ∧ Φ.g u = u ∧
      ∀ x ∈ K, (∀ (P Q : K →ₐ[k] AbsorbingWords.RealHahnSeriesField κ) (b : AbsorbingWords.RealHahnSeriesField κ), PreservesValuation (normValuation _) P → ‖b‖ < 1 →
        IsCoordShift Ch j P b Q → HasSameLeadingTerms P Q → ∀ f : K, (f : AbsorbingWords.RealHahnSeriesField κ) = x → Q f = P f) → Φ.g x = x := by
  subst hK'
  obtain ⟨Φ, hD, hgrp, hgtr, hgu, -, hgK⟩ := exists_parameterFamily_startingFamilyData hBig hHenselizationIsImmediateField hHF hPS henselianFunction_properties Ch j hstd
    hr0 hr1 hgood hne a j₀ ha hu hfin hfin'
  refine ⟨Φ, ⟨hD⟩, hgrp, hgtr, hgu, fun x hx hfix => ?_⟩
  have H : StandingHypotheses Ch j r u := ⟨hgood, isGaussTuple_of_le (le_adjoinParams K a) hu, hr0, hr1, hPS⟩
  have haj : ‖a j₀‖ = 1 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ha.1 j₀)
    simpa [normValuation_apply] using this
  have hs : ‖(1 : AbsorbingWords.RealHahnSeriesField κ) * a j₀‖ ≤ 1 := by rw [one_mul, haj]
  have hsh := (isStartingAction_startingAction (C := Ch) (j := j) (r := r) H isIsometricPoint_adjoinValuation_val hs).1.1
  have hb : ‖(K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val ⟨u, mem_sup_adjoin_simple u⟩ * (1 * a j₀)‖ < 1 := by
    rw [norm_mul, one_mul, haj, mul_one]
    change ‖u‖ < 1
    rw [norm_u H (e := 1) (Or.inl rfl)]; exact_mod_cast hr1
  have hOv : PreservesValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (((K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)).val).comp
      (IntermediateField.inclusion (le_sup_adjoin_simple u))) := preservesValuation_iff.2 fun f => by
    simp [IntermediateField.coe_inclusion]
  have hsg := hasSameLeadingTerms_comp_inclusion (le_sup_adjoin_simple u) (isStartingAction_startingAction (C := Ch) (j := j) (r := r) H isIsometricPoint_adjoinValuation_val hs).2
  have h1 := hfix _ _ _ hOv hb hsh hsg ⟨x, hx⟩ rfl
  simp only [AlgHom.comp_apply] at h1
  have e : IntermediateField.inclusion (le_sup_adjoin_simple u) (⟨x, hx⟩ : K) =
      (⟨x, le_sup_adjoin_simple u hx⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ))) :=
    Subtype.ext (by simp [IntermediateField.coe_inclusion])
  rw [e] at h1
  have h2 := hgK ⟨x, le_sup_adjoin_simple u hx⟩
  rw [h1] at h2
  exact h2

end StartingAction

theorem existsStartingFamilyForHahnGround_of_existsShiftRadius (hA : ExistsShiftRadiusOverValuedGround.{u}) (hF : ExistsChartShiftFixingParams.{u}) (hHahnFieldIsLargeAndComplete : HahnFieldIsLargeAndComplete.{u}) : ValuationAtlases.ExistsStartingFamilyForHahnGround.{u} := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K₀ jT T hK₀ hTG hT0 hMonomialLocalUnifBase K hKeq hValuedFunctionField hMonomialLocalUniformization hFull hPos N a j₀ ha M hM hMfin
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  obtain ⟨hBig, hComp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  have : IsAlgClosed gr.Eb := hBig.ground.1
  have : CharP gr.Eb p := charP_of_injective_algebraMap (algebraMap kk gr.Eb).injective p
  obtain ⟨C, j, hfix⟩ := hF kk gr κ p hrk hH K₀ jT T hK₀ hTG hT0 hMonomialLocalUnifBase K hKeq hValuedFunctionField hMonomialLocalUniformization hFull hPos
  obtain ⟨r, hr0, hr1, hgood, hne⟩ := hA kk gr κ p hrk hH K hValuedFunctionField hMonomialLocalUniformization hFull C j
  have hg : ValuationCharts.GroundFields.IsGround gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ)) := hBig.ground
  have hw : HenselianValuations.IsAdmissibleBase gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ)) := Or.inr hBig.ground
  obtain ⟨θ, G, hstd⟩ := (ValuationCharts.GroundFields.chartHasStandardPresentation hg K C).2
  have hPS := ValuationCharts.GroundFields.existsUniquePointWithCoordinates_of_isGround hg
  have hHenselizationIsImmediateField := HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField hw
  have hHF := HenselianValuations.HenselizationAndKrasner.henselizationProperties p hw
  have hK : Algebra.EssFiniteType gr.Eb K := hValuedFunctionField.1
  obtain ⟨b, hb⟩ := hBig.gauss M hMfin 1 (fun _ => r) (fun _ => hr0)
  have hbu : b = ![b 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [hbu] at hb
  set u := b 0
  have hu := isGaussTuple_of_le hM hb
  have hfin' : Algebra.trdeg gr.Eb (K ⊔ gr.Eb⟮u⟯ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) < Cardinal.aleph0 :=
    trdeg_sup_adjoin_finite hK {u} (finite_singleton u)
  have hfin : Algebra.trdeg gr.Eb (adjoinParams (K ⊔ gr.Eb⟮u⟯) a) < Cardinal.aleph0 :=
    trdeg_sup_adjoin_finite (essFiniteType_sup_adjoin hK {u} (finite_singleton u)) _ (finite_range a)
  have hK' : adjoinParams K ![u] = K ⊔ gr.Eb⟮u⟯ := by
    have : range (![u] : Fin 1 → AbsorbingWords.RealHahnSeriesField κ) = {u} := by
      ext x; simp
    simp only [adjoinParams, this]
  obtain ⟨Φ, hD, hgrp, hgtr, hgu, hfixg⟩ := exists_parameterFamily_aut_eq_self_of_shift_invariant hBig hHenselizationIsImmediateField hHF hPS C j hstd hr0 hr1 hgood hne
    a j₀ ha hu hfin hfin' (adjoinParams K ![u]) hK'
  have hTK : ∀ i, T i ∈ K := fun i => by
    rw [hKeq]
    exact (le_sup_right : adjoin gr.Eb (range T) ≤ adjoinParams K₀ T) (subset_adjoin gr.Eb _ ⟨i, rfl⟩)
  refine ⟨u, r, hr0, hr1, ?_, Φ, hD, hgrp, hgtr, hgu, fun i =>
    hfixg (T i) (hTK i) fun P Q b hP hb' hsh hsg f hf => hfix P Q b hP hb' hsh hsg i f hf⟩
  convert hb using 2 with i
  rw [Subsingleton.elim i 0]
  rfl

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
