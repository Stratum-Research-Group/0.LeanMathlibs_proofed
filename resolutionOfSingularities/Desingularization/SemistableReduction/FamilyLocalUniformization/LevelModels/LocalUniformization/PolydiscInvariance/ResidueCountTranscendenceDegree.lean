import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.BoundaryCountRationalRank
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases MvPolynomial
universe u

variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η)

theorem numResidue_eq_residueTrdeg [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (hK : Algebra.EssFiniteType k K)
    (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (hC : C.IsChart) : C.d = Desingularization.SemistableReduction.TerminalPresentations.residueTrdeg k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) := by
  have hw : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IsAdmissibleBase k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := Or.inr hG
  have hA := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner.abhyankarInequality (k := k) hw
  apply le_antisymm
  · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_residueTrdeg hw hA (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.essFiniteType_of_isImageField hL hK) (fun i => (hL _).2 ⟨_, rfl⟩) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.residuesAlgebraicIndependent_residueCoord C hP)
  · obtain ⟨κ, _, _, ρ, -, hρ⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.exists_residue_algHom (k := k) (w := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)
    let W'' : Fin C.d → (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.valuationSubalgebra : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) :=
      fun l => ⟨P (C.W l), le_of_eq ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_eq_one_iff hP _).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.toFun_residueCoord_eq_one C l))⟩
    have hz : AlgebraicIndependent (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.baseResidueField ρ hρ) (fun l => ρ (W'' l)) :=
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.residuesAlgebraicIndependent_iff ρ hρ W'').1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.residuesAlgebraicIndependent_residueCoord C hP)
    refine Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.residueTrdeg_le_of_hasResidueIn_algebraicClosureAdjoin hρ hw hA (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.essFiniteType_of_isImageField hL hK) (fun l => ρ (W'' l)) ?_
    intro f hfL hf1
    obtain ⟨g, rfl⟩ := (hL f).1 hfL
    obtain ⟨q, hqP, hlt⟩ := hC.2.2.2.1 g (le_of_eq ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_eq_one_iff hP g).1 hf1))
    refine ⟨hf1.le, ?_⟩
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues.mem_algebraicClosureAdjoin_iff]
    by_contra htr
    have hind := (hz.option_iff_transcendental _).2 htr
    have hlift : q ∈ Set.range (MvPolynomial.map (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) k)) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
      exact ⟨⟨q.coeff n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.mem_groundValuationRing_of_le_one hP (hqP.1 n)⟩, rfl⟩
    obtain ⟨q', rfl⟩ := hlift
    let T : Option (Fin C.d) → (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.valuationSubalgebra : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) :=
      fun o => Option.elim o ⟨P g, hf1.le⟩ W''
    have hcomp : (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.baseResidueField ρ hρ) κ).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.baseResidueMap ρ hρ) = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) κ := by
      ext c; rfl
    have K1 : MvPolynomial.aeval (fun o => ρ (T o)) (MvPolynomial.map (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.baseResidueMap ρ hρ) q') =
        ρ (MvPolynomial.aeval T q') := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp]
      exact (DFunLike.congr_fun (MvPolynomial.comp_aeval T ρ) q').symm
    have K2 : ((MvPolynomial.aeval T q' : (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.valuationSubalgebra : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)) : Ω) =
        MvPolynomial.aeval (fun o => (T o : Ω)) (MvPolynomial.map (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) k) q') := by
      rw [MvPolynomial.aeval_map_algebraMap]
      exact (DFunLike.congr_fun (MvPolynomial.comp_aeval T (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.valuationSubalgebra : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω).val) q')
    have hT : (fun o => (T o : Ω)) = fun o => Option.elim o (P g) (fun l => P (C.W l)) := by
      funext o; cases o <;> rfl
    have h0 : ρ (MvPolynomial.aeval T q') = 0 := by
      rw [hρ]
      show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω ((MvPolynomial.aeval T q' : (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.valuationSubalgebra : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)) : Ω) < 1
      rw [K2, hT, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.aeval_optionElim_residueCoord_eq_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_lt_one_iff hP]
      exact hlt
    have hρT : (fun o => ρ (T o)) = fun o => Option.elim o (ρ ⟨P g, hf1.le⟩) (fun l => ρ (W'' l)) := by
      funext o; cases o <;> rfl
    have hne : MvPolynomial.map (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.baseResidueMap ρ hρ) q' ≠ 0 := by
      obtain ⟨m, hm⟩ := hqP.2
      rw [MvPolynomial.coeff_map] at hm
      intro h0'
      have h1 := congrArg (MvPolynomial.coeff m) h0'
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at h1
      have h2 : algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) κ (q'.coeff m) ≠ 0 := (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.algebraMap_ne_zero_iff ρ hρ _).2 (by
        rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding.normValuation_algebraMap hP]; exact hm)
      exact h2 (congrArg Subtype.val h1)
    rw [hρT] at K1
    exact hne ((algebraicIndependent_iff.1 hind) _ (by rw [K1]; exact h0))
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart
