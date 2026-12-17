import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.ImageRingCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.AlgebraicClosureAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.RationalRankResidueTrdeg
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases MvPolynomial
universe u

variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η)

theorem essFiniteType_of_isImageField (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (hK : Algebra.EssFiniteType k K) : Algebra.EssFiniteType k L :=
  (Algebra.EssFiniteType.iff_of_algEquiv
    (P.equivFieldRange.trans (IntermediateField.equivOfEq (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.eq_fieldRange hL).symm))).1 hK

theorem numBoundary_eq_rationalRank [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (hK : Algebra.EssFiniteType k K)
    (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (hC : C.IsChart) : C.r = Desingularization.SemistableReduction.TerminalPresentations.rationalRank k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) := by
  have hw : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IsAdmissibleBase k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := Or.inr hG
  have hA := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner.abhyankarInequality (k := k) hw
  apply le_antisymm
  · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_rationalRank hw hA (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.essFiniteType_of_isImageField hL hK) (fun i => (hL _).2 ⟨_, rfl⟩) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.valuesMulIndependent_boundaryCoord C hP hC)
  · apply csSup_le'
    rintro m ⟨y, hy⟩
    have hy' := (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.valuesMulIndependent_restrictValuation_iff y).1 hy
    choose g hg using fun i => (hL _).1 (y i).2
    have hg0 : ∀ i, g i ≠ 0 := fun i h => hy'.1 i (by show ((y i : L) : Ω) = 0; rw [← hg i, h, map_zero])
    choose n γ a hn hγ ha using fun i => hC.2.2.1 (g i) (hg0 i)
    have hx0 : ∀ j, P (C.x j) ≠ 0 := fun j => (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.valuesMulIndependent_boundaryCoord C hP hC).1 j
    have hpos : ∀ z : Ω, z ≠ 0 → (0 : ℝ) < ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω z : ℝ≥0) : ℝ) := fun z hz =>
      lt_of_le_of_ne (NNReal.coe_nonneg _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.coe_valuation_ne_zero hz).symm
    refine Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.le_of_valuesMulIndependent_of_logValue_mem_span (fun j => P (C.x j)) hy' fun i => ?_
    show Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValue (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ((y i : L) : Ω) ∈ _
    have hyi : ((y i : L) : Ω) ≠ 0 := hy'.1 i
    have hγ0 : algebraMap k Ω (γ i) ≠ 0 := (map_ne_zero _).2 (hγ i)
    have e : ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω ((y i : L) : Ω) : ℝ≥0) : ℝ) ^ n i =
        ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω (γ i)) : ℝ≥0) : ℝ) * ∏ j, ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (P (C.x j)) : ℝ≥0) : ℝ) ^ a i j := by
      rw [← hg i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_apply_eq_toFun hP, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding.normValuation_algebraMap hP]
      simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_apply_eq_toFun hP]
      exact ha i
    have key : (n i : ℝ) * Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValue (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ((y i : L) : Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValue (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (algebraMap k Ω (γ i)) +
        ∑ j, (a i j : ℝ) * Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValue (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (P (C.x j)) := by
      unfold Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValue
      rw [← Real.log_pow, e, Real.log_mul (hpos _ hγ0).ne'
        (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hpos _ (hx0 j)).ne'),
        Real.log_prod (fun j _ => zpow_ne_zero _ (hpos _ (hx0 j)).ne')]
      simp only [Real.log_zpow]
    have hn0 : (n i : ℝ) ≠ 0 := by exact_mod_cast (hn i).ne'
    have hmem : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValue (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (algebraMap k Ω (γ i)) + ∑ j, (a i j : ℝ) * Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValue (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (P (C.x j)) ∈
        Submodule.span ℚ (Set.range fun j => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValue (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (P (C.x j))) ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValueSpan k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := by
      refine add_mem (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨γ i, hγ i⟩, rfl⟩))
        (Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ => ?_))
      have h1 : (a i j : ℝ) * Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValue (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (P (C.x j)) = (a i j : ℚ) • Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValue (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (P (C.x j)) := by
        rw [Rat.smul_def]; push_cast; rfl
      rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have h2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValue (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ((y i : L) : Ω) = ((n i : ℚ)⁻¹) • (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValue (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (algebraMap k Ω (γ i)) +
        ∑ j, (a i j : ℝ) * Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.logValue (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (P (C.x j))) := by
      rw [← key, Rat.smul_def]; push_cast; field_simp
    rw [h2]; exact Submodule.smul_mem _ _ hmem
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart
