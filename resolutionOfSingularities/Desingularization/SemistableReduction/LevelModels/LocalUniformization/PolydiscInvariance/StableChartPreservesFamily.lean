import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LocalHenselizationUnitCoeff
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussDivision
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
universe u

open Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra

theorem stableChartPreservesFamily (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hEv : ExistsIsometricEvaluation vk) (hDM : EmbeddedChartCorrespondence vk) (hRS : SemistableChartLogCoordinates vk)
    (hML : NormBoundOfNonunitsAtLocalization vk) (hKr : KrullDomainProperty vk) : StableChartPreservesFamily vk := by
  intro K _ _ Ω _ _ _ _ N η P L a R₀ S p e g C C' hEmb hB hiso himg hfin hG hloc hcen hM hfam hle hDen hch hrel
    hgn hga hrep hst
  classical
  have hR : η.R = ⊤ := hiso.1
  obtain ⟨ι, hι⟩ := hEv η P L a hEmb hB hiso himg hfin hG
  have hgP : ∀ f, g (P f) = ι ⟨rename e (p.τ f), rename_mem_boundedAlgebraicSeriesAlgebra e hR (hrep.1 f)⟩ :=
    fun f => hrep.2 _ (isIsometricEvaluation_comp_rename e hR hι) f (hrep.1 f)
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground
  have hs : C.s = 0 := hch.2.2.2.2
  obtain ⟨H⟩ := nonempty_henselizationSubalgebra_sup_adjoin hw L C' a hG
  have hCS : C'.R ≤ H.S := le_sup_left.trans H.le
  have hgS : ∀ z ∈ H.S, g z ∈ H.S := fun z hz => by
    rw [H.mem_iff] at hz ⊢; rw [← hst.1]; exact ⟨z, hz, rfl⟩
  have hxS : ∀ i, g (C'.x i) / C'.x i ∈ H.S := fun i => H.mem_iff.2 (hst.2 i)
  have hPR : ∀ f ∈ C.R, P f ∈ C'.R := fun f hf => by
    have : P f ∈ (C'.R : Set Ω) := by rw [hrel.1]; exact ⟨f, hf, rfl⟩
    exact this
  obtain ⟨hSR, hkeepS, -⟩ := hfam.car
  have h0C : (0 : K) ∈ (C.R : Set K) := C.R.zero_mem
  have hτS : ∀ b ∈ S, HasCoeffsIn (C.R : Set K) (rename e (p.τ b)) := fun b hb =>
    hasCoeffsIn_rename e h0C fun d => hle (hSR (hkeepS b hb d))
  have hxN := (hRS.mon C).1
  have hιmul : ∀ (F₁ F₂ : MvPowerSeries (Fin N) K) (h₁ : F₁ ∈ boundedAlgebraicSeriesAlgebra η (Fin N)) (h₂ : F₂ ∈ boundedAlgebraicSeriesAlgebra η (Fin N)),
      ι ⟨F₁ * F₂, mul_mem h₁ h₂⟩ = ι ⟨F₁, h₁⟩ * ι ⟨F₂, h₂⟩ := fun F₁ F₂ h₁ h₂ => map_mul ι ⟨F₁, h₁⟩ ⟨F₂, h₂⟩
  have hιC : ∀ c : K, ι ⟨MvPowerSeries.C c, C_mem_boundedAlgebraicSeriesAlgebra hR c⟩ = P c := fun c => hι.1 c _
  have hK : ∀ (f c : K) (hF : rename e (p.τ f) * MvPowerSeries.C c ∈ boundedAlgebraicSeriesAlgebra η (Fin N)), ι ⟨_, hF⟩ ∈ H.S →
      ∃ H' G' : MvPowerSeries (Fin N) K, HasCoeffsIn (C.R : Set K) H' ∧ HasUnitCoeff C.R H' ∧ HasCoeffsIn (C.R : Set K) G' ∧
        H' * (rename e (p.τ f) * MvPowerSeries.C c) = G' := fun f c hF hl =>
    exists_hasUnitCoeff_mul_eq_of_mem_localHenselization η P L a R₀ S p e C C' hML hB hiso himg hG hcen hM hfam hle hrel ι hι f c hF (H.mem_iff.1 hl)
  have hkeep : MapsCoeffsInto p.τ (C.R : Set K) := by
    intro f hf
    obtain ⟨b, hbS, hbM, hfb⟩ := hDen.2 f hf
    have hPb := ((hDM η P L C C' hiso himg hs hrel).1 b).1 hbM
    obtain ⟨γ, α, β, hγ, hα⟩ := hbM
    have hb0 : b ≠ 0 := by
      intro h; rw [h, zero_div] at hα; exact hα.2.1 rfl
    have hbE := rename_mem_boundedAlgebraicSeriesAlgebra e hR (hrep.1 b)
    have hnE := rename_mem_boundedAlgebraicSeriesAlgebra e hR (hrep.1 (f * b))
    have hcE := C_mem_boundedAlgebraicSeriesAlgebra (σ := Fin N) hR b⁻¹
    have hcb : ∀ F : MvPowerSeries (Fin N) K, MvPowerSeries.C b * (F * MvPowerSeries.C b⁻¹) = F := fun F => by
      rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hb0, map_one, mul_one]
    have hF₁ : HasCoeffsIn (C.R : Set K) (rename e (p.τ b) * MvPowerSeries.C b⁻¹) := by
      obtain ⟨H', G', hH', hU', hG', hE'⟩ := hK b b⁻¹ (mul_mem hbE hcE) (by
        rw [hιmul _ _ hbE hcE, hιC, ← hgP, map_inv₀]
        exact apply_mul_inv_mem_of_isMonomial H g hgn hgS C' hCS hxS hPb)
      exact hasCoeffsIn_of_mul_eq_of_hasUnitCoeff hKr C.pt hH' hU' hb0 (by rw [hcb]; exact hτS b hbS) hG' hE'
    have hF₂ : HasCoeffsIn (C.R : Set K) (rename e (p.τ (f * b)) * MvPowerSeries.C b⁻¹) := by
      obtain ⟨H', G', hH', hU', hG', hE'⟩ := hK (f * b) b⁻¹ (mul_mem hnE hcE) (by
        rw [hιmul _ _ hnE hcE, hιC, ← hgP, map_mul P, map_mul g, map_inv₀, mul_assoc]
        exact mul_mem (hgS _ (hCS (hPR f hf))) (apply_mul_inv_mem_of_isMonomial H g hgn hgS C' hCS hxS hPb))
      exact hasCoeffsIn_of_mul_eq_of_hasUnitCoeff hKr C.pt hH' hU' hb0 (by rw [hcb]; exact hτS _ hfb) hG' hE'
    obtain ⟨F', hF', hFF'⟩ := exists_mul_eq_one_of_constantCoeff_eq_one hF₁ (by
      rw [map_mul, constantCoeff_rename, p.id0, constantCoeff_C, mul_inv_cancel₀ hb0])
    have heq : rename e (p.τ f) = (rename e (p.τ (f * b)) * MvPowerSeries.C b⁻¹) * F' := by
      calc rename e (p.τ f) = rename e (p.τ f) * (rename e (p.τ b) * MvPowerSeries.C b⁻¹ * F') := by
            rw [hFF', mul_one]
        _ = _ := by rw [map_mul p.τ, map_mul (rename e)]; ring
    have := hasCoeffsIn_mul hF₂ hF'
    rw [← heq] at this
    exact hasCoeffsIn_of_hasCoeffsIn_rename e this
  refine ⟨hkeep, fun i => ?_, fun j => absurd (hs ▸ j.2 : (j : ℕ) < 0) (Nat.not_lt_zero _)⟩
  have hxR := (hxN i).1
  have hx0 := C.x_ne i
  have hxE := rename_mem_boundedAlgebraicSeriesAlgebra e hR (hrep.1 (C.x i))
  have hcE := C_mem_boundedAlgebraicSeriesAlgebra (σ := Fin N) hR (C.x i)⁻¹
  obtain ⟨hr, -, -, hxr, -, -⟩ := hrel.2
  have hPx : P (C.x i) = C'.x (Fin.cast hr.symm i) := by rw [hxr]; simp
  obtain ⟨H', G', hH', hU', hG', hE'⟩ := hK (C.x i) (C.x i)⁻¹ (mul_mem hxE hcE) (by
    rw [hιmul _ _ hxE hcE, hιC, ← hgP, map_inv₀, hPx, ← div_eq_mul_inv]; exact hxS _)
  have hU : HasCoeffsIn (C.R : Set K) (rename e (p.τ (C.x i)) * MvPowerSeries.C (C.x i)⁻¹) := by
    refine hasCoeffsIn_of_mul_eq_of_hasUnitCoeff hKr C.pt hH' hU' hx0 ?_ hG' hE'
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hx0, map_one, mul_one]
    exact hasCoeffsIn_rename e h0C (hkeep _ hxR)
  refine ⟨p.τ (C.x i) * MvPowerSeries.C (C.x i)⁻¹, hasCoeffsIn_of_hasCoeffsIn_rename e (by rw [map_mul, rename_C]; exact hU),
    by rw [map_mul, p.id0, constantCoeff_C, mul_inv_cancel₀ hx0], ?_⟩
  rw [mul_comm (p.τ (C.x i)), ← mul_assoc, ← map_mul, mul_inv_cancel₀ hx0, map_one, one_mul]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
