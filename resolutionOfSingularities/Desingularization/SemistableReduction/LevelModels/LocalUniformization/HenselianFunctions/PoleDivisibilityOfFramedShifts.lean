import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinedGeneratorTails
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SeriesPoles
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization


variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem framedShiftPoleDivisibility_of_seriesPoleDivisibility (hS : SeriesPoleDivisibility k Ω) : FramedShiftPoleDivisibility k Ω := by
  intro _ _ _ hB L N a A z j Φ C hGa hAx hFix hSt hA₀ hSg hz hz1 hzF n μ hn hμ hμR hζ e
  refine hS hB L C N a j hGa z hz hz1 hzF (fun e => A.coeff e n) (Φ.g n) μ (fun e => hSg (A.Sg_co n e hn)) hμ hμR
    (hAx.1 n hn) ?_ hζ e
  have hw := Jets.isGround_of_isLargeExtension hB
  obtain ⟨C', hC', -⟩ := existsProductChart hw L C N a hGa
  obtain ⟨⟨S, hS', hCS, -, hinv⟩, -⟩ := chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (ValuationCharts.GroundFields.chartRingsNormal hw) (adjoinParams L a) C'
  have hSe : (S : Set Ω) = localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) := by
    rw [hS', hC']; exact BallNormStability.localHenselization_centerSubalgebra _ _
  have hRC : ∀ x ∈ C.R, x ∈ C'.R := fun x hx => by
    rw [hC']; exact BallNormStability.le_centerSubalgebra _ _ (Algebra.mem_sup_left hx)
  have hRS : ∀ x ∈ C.R, x ∈ S := fun x hx => hCS (hRC x hx)
  have hajC : a j ∈ C'.R := by
    rw [hC']; exact BallNormStability.le_centerSubalgebra _ _ (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨j, rfl⟩))
  intro E
  rw [← hSe]
  by_cases hz0 : z = 0
  · rcases Nat.eq_zero_or_pos E with rfl | hE
    · simp only [Finset.sum_range_zero, sub_zero, pow_zero, div_one]
      have hn' : (n : Ω) ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) := by
        rw [← hSe]; exact hRS _ (hSg hn)
      have := Set.mem_image_of_mem Φ.g hn'
      rw [hSt.1, ← hSe] at this; exact this
    · rw [hz0, zero_pow hE.ne', div_zero]; exact zero_mem _
  have hRle : ∀ x ∈ C.R, ‖x‖ ≤ 1 := fun x hx => FlowRingFormIffBallForm.norm_le_one_of_mem_ring C hx
  have haj1 : ‖a j‖ ≤ 1 := (LocalHenselianPoints.normValuation_eq_one_iff.1 (hGa.1 j)).le
  have hSgR : ∀ x ∈ A.Sg, x ∈ C.R := fun x hx => hSg hx
  have htt : ∀ i e, A.coeff e (A.tt i) ∈ C.R := fun i e => hSg (A.Sg_co _ e (A.tt_mem i))
  have hθSg : ((A.θ : L) : Ω) ∈ A.Sg := Jets.mem_axisRing_of_mem_adjoinGenerators A (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hθ : ∀ e, A.coeff e A.θ ∈ C.R := fun e => hSg (A.Sg_co _ e hθSg)
  have T_tt : ∀ i, Jets.TailsMem A Φ.g z (a j) S (A.tt i) := fun i => by
    obtain ⟨d, hd⟩ := A.poly i
    exact Jets.tailsMem_of_coeff_eventually_zero C.R hRS hz hz0 (hCS hajC) (A.tt i) (htt i) d hd (hAx.1 _ (A.tt_mem i))
  have T_x0 : Jets.TailsMem A Φ.g z (a j) S A.x0 := by
    classical
    choose d hd using A.poly
    have hdM : ∀ i, d i < (∑ i, d i) + 1 := fun i => by
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i); omega
    exact Jets.tailsMem_complementCoord A Φ.g Φ.iso z (a j) C.R S hRS hz hz0 (hCS hajC) hSgR hinv ((∑ i, d i) + 1)
      (fun i e he => hd i e (by have := hdM i; omega))
      (fun i => Jets.jet_eq_of_hasSum _ (d i) (hd i) (hAx.1 _ (A.tt_mem i)) _ (hdM i))
  have T_θ := Jets.tailsMem_etaleGenerator hw A Φ.g Φ.iso z (a j) C' S hS' (fun x hx => hCS hx) C.R hRC hRle hz hz0 hz1
    hajC haj1 hSgR htt hθ (fun i => hAx.1 _ (A.tt_mem i)) (hAx.1 _ hθSg)
  have T_n := Jets.tailsMem_of_mem_axisRing A Φ.g Φ.iso z (a j) S C.R hRS hz hz0 (hCS hajC) hSgR hinv T_tt T_x0 T_θ n hn E
  rw [Jets.jet_eq_sum] at T_n
  exact T_n

theorem flowCoeffsIntegralOfStable_of_seriesPoleDivisibility (hS : SeriesPoleDivisibility k Ω) : FlowCoeffsIntegralOfStable k Ω :=
  flowCoeffsIntegralOfStable_of_framedShiftPoleDivisibility (framedShiftPoleDivisibility_of_seriesPoleDivisibility hS)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
