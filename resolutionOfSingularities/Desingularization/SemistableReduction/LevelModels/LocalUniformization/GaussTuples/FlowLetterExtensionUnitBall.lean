import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.BallMoveTransfer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormalizedCoeffsOfMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AtlasPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CorankZero
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace UnitBallNormBounds
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_apply_le_one_and_lt_one_of_isInUnitBall {K : IntermediateField k Ω} (R : ValuationChart (normValuation Ω) K) {π : R.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}
    (hπ : IsInUnitBall (normValuation Ω) R.R R.x π) (f : R.R) : ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1) := by
  have h1 : ‖π f - f‖ < 1 := by
    have h : ‖π f - f‖₊ < 1 := hπ.1 f
    have := NNReal.coe_lt_coe.mpr h
    simpa using this
  have hf : ‖(f : Ω)‖ ≤ 1 := by
    have : ‖(f : Ω)‖₊ ≤ 1 := R.valuation_le_one f.2
    exact_mod_cast this
  have e : π f = (π f - f) + f := by ring
  refine ⟨?_, fun h => ?_⟩
  · rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le hf)
  · rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h)

end UnitBallNormBounds
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.UnitBallNormBounds

theorem ballMoveTransfer_true_of_flowLetterExtensionEvalSeries {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (h : FlowLetterExtensionEvalSeries k Ω) : BallMoveTransfer k Ω true := by
  intro _ _ _ hBig K p N n nA a FF ℓA X i A z hser hB₀ hzm hzρ hρν hzν F R emb Zs A' hC2R hmono hco hA'Sg
    hZsτ hA'R hZsR zR ez π π' c c'' hez hπ hπ' hc hcc
  rw [if_pos rfl]
  rintro ⟨hMZ, hMS⟩
  refine ⟨hMZ, fun π₂ hπ₂ => ?_⟩
  obtain ⟨B₀, hB₀aff, hSgB₀, hDen⟩ := hB₀
  obtain ⟨zν, hzν⟩ := hzν
  have hT := X.hA i
  have h12 : X.C₁.R ≤ X.C₂.R := hT.le.1.1
  have hSg1 : (A.Sg : Set Ω) ⊆ X.C₁.R := by
    rw [hSgB₀]
    exact StabilizingGaussExtensionCorankZero.localizationAtCenter_subset_ring X.C₁ hDen.1
  have hRmem : ∀ b : chartSubring X.C₂, emb (b : K) ∈ R.R := fun b => (hC2R b b.2).1
  have hπ₂' : ∀ b : chartSubring X.C₂, π₂ b = π ⟨emb (b : K), hRmem b⟩ := fun b => hπ₂ b _ rfl
  have hQ : ∀ r : chartSubring X.C₂, ‖π₂ r‖ ≤ 1 ∧ (restrictValuation (normValuation Ω) K (r : K) < 1 → ‖π₂ r‖ < 1) := by
    intro r
    rw [hπ₂' r]
    obtain ⟨h1, h2⟩ := norm_apply_le_one_and_lt_one_of_isInUnitBall R hπ ⟨emb (r : K), hRmem r⟩
    refine ⟨h1, fun hr => h2 ((hC2R r r.2).2 ?_)⟩
    have : ‖((r : K) : Ω)‖₊ < 1 := hr
    exact_mod_cast this
  have hνm : X.C₂.IsMonomial ((X.νA : K) : Ω) := hT.mono
  obtain ⟨hνRm, hνn⟩ := hmono X.νA hνm
  have hπν : ‖π₂ X.νA‖ = ‖((X.νA : K) : Ω)‖ := by
    rw [hπ₂', FlowRingFormIffBallForm.norm_apply_of_isMonomial R hπ _ hνRm, hνn]
  have hσ : ‖π₂ X.νA * c‖ ≤ 1 := by
    rw [norm_mul, hπν]
    have h1 : ‖((X.νA : K) : Ω)‖₊ * ‖c‖₊ ≤ 1 := by
      calc _ ≤ ‖((X.νA : K) : Ω)‖₊ * X.ρA := by gcongr
        _ = 1 := by rw [mul_comm]; exact hρν
    exact_mod_cast h1
  have hadm : IsAdmissiblePoint (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₂) 1) (evalPoint π₂ fun _ => π₂ X.νA * c) :=
    ExtensionTransfer.isAdmissiblePoint_evalPoint_of_norm_le_one (v := restrictValuation (normValuation Ω) K) (chartSubring X.C₂) π₂ hQ _ (fun _ => hσ)
  have hzνK : ((zν : K) * (X.νA : K) : K) = z := Subtype.ext hzν
  have hzν1 : ‖((zν : K) : Ω)‖ < 1 := by
    have e1 : ‖((zν : K) : Ω)‖₊ = ‖(z : Ω)‖₊ * X.ρA := by
      rw [← hzν, nnnorm_mul, mul_assoc, mul_comm ‖((X.νA : K) : Ω)‖₊, hρν, mul_one]
    have : ‖((zν : K) : Ω)‖₊ < 1 := e1 ▸ hzρ
    exact_mod_cast this
  have hez' : π ez = π₂ zν * π₂ X.νA := by
    rw [hπ₂', hπ₂', ← map_mul]
    congr 1
    apply Subtype.ext
    show (ez : Ω) = emb (zν : K) * emb (X.νA : K)
    rw [hez, ← map_mul, hzνK]
  have key : ∀ b : chartSubring X.C₁, ((b : K) : Ω) ∈ A.Sg → ∀ f : R.R, (f : Ω) = emb (b : K) →
      π' f = X.TA i (evalPoint π₂ fun _ => π₂ X.νA * c) b := by
    intro b hb f hf
    have hcoK : ∀ e, A.coeff e (b : K) ∈ K := fun e => StabilizingGaussExtensionCorankZero.coeff_mem A e b
    have hco2 : ∀ e, A.coeff e (b : K) ∈ X.C₂.R := fun e => h12 (hSg1 (A.Sg_co b e hb))
    let co : ℕ → chartSubring X.C₂ := fun e => ⟨⟨A.coeff e b, hcoK e⟩, hco2 e⟩
    have hs := h hBig K A z (ℓA i) hser X.C₁ X.C₂ X.νA (X.TA i) hT hSg1 zν hzνK hzν1 π₂ _ hadm b co hb
      (fun e => rfl)
    have hmemS : emb (b : K) ∈ (A'.Sg : Set Ω) := by
      rw [hA'Sg]
      exact StabilizingGaussExtensionCorankZero.subset_localizationAtCenter _ ((le_sup_left : _ ≤ _ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Zs)
        (Algebra.subset_adjoin ⟨(b : K), hb, rfl⟩))
    let fF : F := ⟨emb b, R.mem_field_of_mem_ring (hA'R hmemS)⟩
    obtain ⟨co', hco', hsum⟩ := hMS fF f hmemS hf.symm
    have hterm : ∀ e, π (co' e) = π₂ (co e) := by
      intro e
      rw [hπ₂']
      congr 1
      apply Subtype.ext
      rw [hco' e]
      exact hco b ⟨A.coeff e b, hcoK e⟩ fF e rfl rfl
    have hz : π zR * c'' = π₂ zν * (π₂ X.νA * c) := by
      rw [hcc, hez', mul_assoc]
    refine hsum.unique ?_
    simp only [hterm, hz]
    exact hs
  intro b f hf
  obtain ⟨d, hdB, hdm, hbd⟩ := hDen.2 ((b : K) : Ω) b.2
  have hdK : d ∈ K := StabilizingGaussExtensionCorankZero.mem_of_isAffineModel hB₀aff hdB
  let dR : chartSubring X.C₁ := ⟨⟨d, hdK⟩, hDen.1 hdB⟩
  have hSgB : ∀ x ∈ B₀, x ∈ (A.Sg : Set Ω) := fun x hx => by
    rw [hSgB₀]
    exact StabilizingGaussExtensionCorankZero.subset_localizationAtCenter _ hx
  have hdR : emb (⟨d, hdK⟩ : K) ∈ R.R := (hC2R ⟨d, hdK⟩ (h12 (hDen.1 hdB))).1
  have e1 := key dR (hSgB d hdB) ⟨emb ⟨d, hdK⟩, hdR⟩ rfl
  have e2 := key (b * dR) (hSgB _ hbd) (f * ⟨emb ⟨d, hdK⟩, hdR⟩) (by
    show (f : Ω) * emb ⟨d, hdK⟩ = emb ((b : K) * ⟨d, hdK⟩)
    rw [hf, map_mul])
  rw [map_mul, map_mul, e1] at e2
  have hne : X.TA i (evalPoint π₂ fun _ => π₂ X.νA * c) dR ≠ 0 := by
    rw [← e1]
    obtain ⟨hRm, hRn⟩ := hmono ⟨d, hdK⟩ (ValuationChart.IsRefinedBy.isMonomial hT.le hdm)
    intro h0
    have hn := FlowRingFormIffBallForm.norm_apply_of_isMonomial R hπ' ⟨emb ⟨d, hdK⟩, hdR⟩ hRm
    rw [h0, norm_zero, eq_comm, norm_eq_zero] at hn
    exact hRm.ne_zero hn
  exact mul_right_cancel₀ hne e2
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
