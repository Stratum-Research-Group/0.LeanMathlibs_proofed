import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FramedShiftPoles
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Jets
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isGround_of_isLargeExtension (hB : IsLargeExtension k Ω) : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground

theorem exists_subalgebra_eq_localHenselization [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) {L : IntermediateField k Ω}
    (C : ValuationChart (normValuation Ω) L) {N : ℕ} (a : Fin N → Ω) (hGa : IsGaussTuple (normValuation Ω) L.val a 1) :
    ∃ S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, (S : Set Ω) = localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) ∧
      (∀ f ∈ C.R, f ∈ S) ∧ ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S := by
  have hw := isGround_of_isLargeExtension hB
  obtain ⟨C', hC', -⟩ := existsProductChart hw L C N a hGa
  obtain ⟨⟨S, hS, hRS, -, hinv⟩, -⟩ := chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (ValuationCharts.GroundFields.chartRingsNormal hw) (adjoinParams L a) C'
  refine ⟨S, by rw [hS, hC']; exact BallNormStability.localHenselization_centerSubalgebra _ _, fun f hf => hRS ?_, hinv⟩
  rw [hC']
  exact BallNormStability.le_centerSubalgebra _ _ (Algebra.mem_sup_left hf)

theorem aut_boundaryCoord_div_mem_and_inv_mem {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (Φ : ParameterFamily L a)
    (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hSe : (S : Set Ω) = localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)))
    (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) (hSt : IsStableUnder C a Φ.g) (i : Fin C.r) :
    Φ.g (C.x i) / C.x i ∈ S ∧ (Φ.g (C.x i) / C.x i)⁻¹ ∈ S := by
  have h1 : Φ.g (C.x i) / C.x i ∈ S := by
    have := hSt.2 i
    rw [← hSe] at this
    exact this
  refine ⟨h1, hinv _ h1 ?_⟩
  show ‖Φ.g (C.x i) / C.x i‖₊ = 1
  have hn : ‖Φ.g (C.x i)‖₊ = ‖C.x i‖₊ := Subtype.ext (Φ.iso _)
  rw [nnnorm_div, hn, div_self (nnnorm_ne_zero_iff.2 (C.valIndep.1 i))]

theorem aut_div_mem_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (Φ : ParameterFamily L a)
    (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hSe : (S : Set Ω) = localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)))
    (hRS : ∀ f ∈ C.R, f ∈ S) (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) (hSt : IsStableUnder C a Φ.g)
    {b : Ω} (hb : C.IsMonomial b) : Φ.g b / b ∈ S := by
  have gS : ∀ f ∈ S, Φ.g f ∈ S := fun f hf => by
    have hf' : f ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) := by
      rw [← hSe]; exact hf
    have := Set.mem_image_of_mem Φ.g hf'
    rw [hSt.1, ← hSe] at this
    exact this
  obtain ⟨γ, hγ, u, huR, hu, m, rfl⟩ := hb
  have hγ0 : algebraMap k Ω γ ≠ 0 := (_root_.map_ne_zero _).2 hγ
  have key : Φ.g (algebraMap k Ω γ * u * ∏ i, C.x i ^ m i) / (algebraMap k Ω γ * u * ∏ i, C.x i ^ m i) =
      (Φ.g u * u⁻¹) * ∏ i, (Φ.g (C.x i) / C.x i) ^ m i := by
    rw [map_mul, map_mul, AlgEquiv.commutes, mul_assoc, mul_assoc (algebraMap k Ω γ), mul_div_mul_left _ _ hγ0,
      map_prod]
    simp only [map_zpow₀, div_zpow, Finset.prod_div_distrib]
    ring
  rw [key]
  refine mul_mem (mul_mem (gS u (hRS u huR)) (hinv u (hRS u huR) hu)) (prod_mem fun i _ => ?_)
  obtain ⟨h1, h2⟩ := aut_boundaryCoord_div_mem_and_inv_mem C Φ S hSe hinv hSt i
  exact zpow_mem_of_inv_mem S h1 h2 (m i)

end Jets

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem flowCoeffsIntegralOfStable_of_framedShiftPoleDivisibility (hP : FramedShiftPoleDivisibility k Ω) : FlowCoeffsIntegralOfStable k Ω := by
  intro _ _ _ hB L N a A z j Φ C hGa hAx hFix hSt hA₀ hSg hz hz1 hzF
  obtain ⟨S, hSe, hRS, hinv⟩ := Jets.exists_subalgebra_eq_localHenselization hB C a hGa
  have gS : ∀ f ∈ C.R, Φ.g f ∈ S := fun f hf => by
    have hf' : f ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) := by
      rw [← hSe]; exact hRS f hf
    have := Set.mem_image_of_mem Φ.g hf'
    rw [hSt.1, ← hSe] at this
    exact this
  have hP' := fun n μ hn hμ hμR hζ => hP hB L N a A z j Φ C hGa hAx hFix hSt hA₀ hSg hz hz1 hzF n μ hn hμ hμR hζ
  obtain ⟨A₀, -, hA₀S, hDen⟩ := hA₀
  have hbeta : ∀ b : L, (b : Ω) ∈ A₀ → C.IsMonomial (b : Ω) → ∀ e, z ^ e * A.coeff e b / b ∈ C.R := fun b hbA hbM =>
    hP' b b (hA₀S hbA) hbM (hDen.1 hbA) (by rw [← hSe]; exact Jets.aut_div_mem_of_isMonomial C Φ S hSe hRS hinv hSt hbM)
  refine ⟨fun f hf e => ?_, fun i f hf e => ?_⟩
  · obtain ⟨b, hbA, hbM, hfb⟩ := hDen.2 _ hf
    set bL : L := ⟨b, FlowRingFormIffBallForm.mem_of_mem_ring C (hDen.1 hbA)⟩ with hbL
    have hb0 : (b : Ω) ≠ 0 := Jets.ne_zero_of_isMonomial C hbM
    have hn : (((f * bL : L)) : Ω) = f * b := rfl
    have hν := hP' (f * bL) b (by rw [hn]; exact hA₀S hfb) hbM (hDen.1 hbA) (by
      rw [← hSe, hn, map_mul, mul_div_assoc]
      exact mul_mem (gS f hf) (Jets.aut_div_mem_of_isMonomial C Φ S hSe hRS hinv hSt hbM))
    refine Jets.coeff_mem_of_antidiagonal_sum_mem C.R (fun e => z ^ e * A.coeff e f) (fun e => z ^ e * A.coeff e bL / b)
      (fun e => z ^ e * A.coeff e (f * bL) / b) ?_ (hbeta bL hbA hbM) hν (fun e => ?_) e
    · simp only [pow_zero, one_mul, FlowRingFormIffBallForm.coeff_zero_apply]
      exact div_self hb0
    · have := Jets.pow_mul_coeff_mul_div_mul_eq_sum A z 1 b f bL e
      simp only [one_mul, div_one] at this
      exact this
  · have hxR : C.x i ∈ C.R := (C.x_mem i).1
    obtain ⟨b, hbA, hbM, hfb⟩ := hDen.2 _ hxR
    set bL : L := ⟨b, FlowRingFormIffBallForm.mem_of_mem_ring C (hDen.1 hbA)⟩ with hbL
    have hb0 : (b : Ω) ≠ 0 := Jets.ne_zero_of_isMonomial C hbM
    have hn : (((f * bL : L)) : Ω) = C.x i * b := by rw [← hf]; rfl
    have hμ : C.IsMonomial (C.x i * b) := Jets.isMonomial_mul C (Jets.isMonomial_boundaryCoord C i) hbM
    have hν := hP' (f * bL) (C.x i * b) (by rw [hn]; exact hA₀S hfb) hμ (mul_mem hxR (hDen.1 hbA)) (by
      rw [← hSe, hn, map_mul, mul_div_mul_comm]
      exact mul_mem (Jets.aut_boundaryCoord_div_mem_and_inv_mem C Φ S hSe hinv hSt i).1 (Jets.aut_div_mem_of_isMonomial C Φ S hSe hRS hinv hSt hbM))
    refine Jets.coeff_mem_of_antidiagonal_sum_mem C.R (fun e => z ^ e * A.coeff e f / C.x i) (fun e => z ^ e * A.coeff e bL / b)
      (fun e => z ^ e * A.coeff e (f * bL) / (C.x i * b)) ?_ (hbeta bL hbA hbM) hν (fun e => ?_) e
    · simp only [pow_zero, one_mul, FlowRingFormIffBallForm.coeff_zero_apply]
      exact div_self hb0
    · exact Jets.pow_mul_coeff_mul_div_mul_eq_sum A z (C.x i) b f bL e

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
