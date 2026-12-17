import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LaurentMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

theorem pow_mul_coeff_mem_ring (hSg : (A.Sg : Set Ω) ⊆ C.R) (g : L) (hg : (g : Ω) ∈ A.Sg) (e : ℕ) :
    (z : Ω) ^ e * A.coeff e g ∈ C.R :=
  Subalgebra.mul_mem _ (Subalgebra.pow_mem _ z.2 e) (hSg (A.Sg_co g e hg))

theorem norm_scaledCoeff_le_of_isInUnitBall [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (hz0 : (z : Ω) ≠ 0) (hz1 : ‖(z : Ω)‖ < 1) (hzM : C.IsMonomial (z : Ω))
    (hball : ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π')
    (f : L) (hf : (f : Ω) ∈ C.R) (d : L) (hdM : C.IsMonomial (d : Ω)) (hdR : (d : Ω) ∈ C.R)
    (hnSg : ((f * d : L) : Ω) ∈ A.Sg) (D : ℝ) (hD : 0 ≤ D)
    (hfD : ∀ π', IsInUnitBall (normValuation Ω) C.R C.x π' → ‖π' ⟨f, hf⟩‖ * ‖(d : Ω)‖ ≤ D)
    (π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (e : ℕ) :
    ‖π ⟨(z : Ω) ^ e * A.coeff e (f * d), pow_mul_coeff_mem_ring A C z hSg _ hnSg e⟩‖ ≤ D := by
  have hz : ‖π z‖ = ‖(z : Ω)‖ := norm_apply_of_isMonomial C hπ z hzM
  let coR : ℕ → C.R := fun e => ⟨A.coeff e (f * d), hSg (A.Sg_co _ e hnSg)⟩
  have hsplit : ∀ e, (⟨(z : Ω) ^ e * A.coeff e (f * d), pow_mul_coeff_mem_ring A C z hSg _ hnSg e⟩ : C.R) = z ^ e * coR e :=
    fun e => Subtype.ext (by simp [coR])
  let a : ℕ → Ω := fun e => π ⟨(z : Ω) ^ e * A.coeff e (f * d), pow_mul_coeff_mem_ring A C z hSg _ hnSg e⟩
  have ha : ∀ e, ‖a e‖ ≤ 1 * ‖(z : Ω)‖ ^ e := by
    intro e
    simp only [a]
    rw [hsplit, map_mul, map_pow, norm_mul, norm_pow, hz, one_mul]
    calc ‖(z : Ω)‖ ^ e * ‖π (coR e)‖ ≤ ‖(z : Ω)‖ ^ e * 1 := by
          gcongr; exact norm_le_one_of_isInUnitBall C hπ _
      _ = ‖(z : Ω)‖ ^ e := mul_one _
  refine norm_coeff_le_of_norm_tsum_mul_pow_le hB (z : Ω) hz0 hz1 a 1 ha D hD (fun c hc => ?_) e
  obtain ⟨π', hπ', hmv⟩ := hball π hπ c hc
  obtain ⟨co, hco, hs⟩ := hmv.2 (f * d) ⟨((f * d : L) : Ω), hSg hnSg⟩ hnSg rfl
  have heq : (fun e => π (co e) * (π z * c) ^ e) = fun e => a e * c ^ e := by
    ext e
    have hce : co e = coR e := Subtype.ext (hco e)
    simp only [a]
    rw [hsplit, hce, map_mul, map_pow, mul_pow]; ring
  rw [heq] at hs
  rw [hs.tsum_eq]
  have hfd : (⟨((f * d : L) : Ω), hSg hnSg⟩ : C.R) = ⟨f, hf⟩ * ⟨d, hdR⟩ :=
    Subtype.ext (by simp)
  rw [hfd, map_mul, norm_mul, norm_apply_of_isMonomial C hπ' ⟨d, hdR⟩ hdM]
  exact hfD π' hπ'

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
