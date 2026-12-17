import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.LocalHenselizationUnitCoeff
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement
universe u

namespace CoefficientSubalgebra
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_of_C_mul_of_prime (m : MonomialOrder σ) {R : Subalgebra k K} {x : K} (hxR : x ∈ R) (hx : x ≠ 0)
    (hpr : ∀ f ∈ R, ∀ g ∈ R, f * g / x ∈ R → f / x ∈ R ∨ g / x ∈ R)
    {H F G : MvPowerSeries σ K} (hH : HasCoeffsIn (R : Set K) H) (hH1 : ∃ e, coeff e H / x ∉ R)
    (hF : HasCoeffsIn (R : Set K) (MvPowerSeries.C x * F)) (hG : HasCoeffsIn (R : Set K) G) (hE : H * F = G) :
    HasCoeffsIn (R : Set K) F := by
  have := (isCancellableDenominator_of_prime m hxR hx hpr hH hH1).2.2 _ G hF hG (by rw [← hE]; ring)
  have e : MvPowerSeries.C x * F * MvPowerSeries.C x⁻¹ = F := by
    rw [mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hx, map_one, one_mul]
  rwa [e] at this

theorem exists_coeff_div_not_mem_of_hasUnitCoeff {R : Subalgebra k K} {x : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits R) (hx0 : x ≠ 0) {H : MvPowerSeries σ K}
    (hU : HasUnitCoeff R H) : ∃ e, coeff e H / x ∉ R := by
  obtain ⟨d, hd⟩ := hU
  refine ⟨d, fun h => hx.2 ⟨hx.1, hx0, ?_⟩⟩
  have : x⁻¹ = (coeff d H)⁻¹ * (coeff d H / x) := by
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hd.2.1, one_mul]
  rw [this]; exact mul_mem hd.2.2 h

end CoefficientSubalgebra
open Desingularization.SemistableReduction.CubeTranslations.CoefficientSubalgebra

theorem stableChartPreservesFamily_of_isometricEvaluationExists (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hEv : IsometricEvaluationExists k) (hDM : ImageChartCorrespondence k) (hRS : RegularChartLogCoordCorrespondence k) :
    StableChartPreservesFamily k := by
  intro K _ _ Ω _ _ _ _ N η P L a R₀ S p e g C C' hEmb hB hiso himg hfin hG hloc hcen hM hfam hle hDen hch hrel
    hgn hga hrep hst
  classical
  have hR : η.R = ⊤ := hiso.1
  obtain ⟨ι, hι⟩ := hEv η P L a hEmb hB hiso himg hfin hG
  have hgP : ∀ f, g (P f) = ι ⟨rename e (p.τ f), rename_mem_boundedAlgebraicSeriesAlgebra e hR (hrep.1 f)⟩ :=
    fun f => hrep.2 _ (isIsometricEvaluation_comp_renameOnBoundedSeries e hR hι) f (hrep.1 f)
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => LocalHenselianPoint.normValuation_eq_one_iff.2 (hB.triv c hc)
  obtain ⟨H⟩ := nonempty_henselizationSubalgebra_sup_adjoin hw L C' a hG
  have hCS : C'.R ≤ H.S := le_sup_left.trans H.le_subalgebra
  have hgS : ∀ z ∈ H.S, g z ∈ H.S := fun z hz => by
    rw [H.mem_subalgebra_iff] at hz ⊢; rw [← hst.1]; exact ⟨z, hz, rfl⟩
  have hxS : ∀ i, g (C'.x i) / C'.x i ∈ H.S := fun i => H.mem_subalgebra_iff.2 (hst.2 i)
  have hPR : ∀ f ∈ C.R, P f ∈ C'.R := fun f hf => by
    have : P f ∈ (C'.R : Set Ω) := by rw [hrel.1]; exact ⟨f, hf, rfl⟩
    exact this
  obtain ⟨hSR, hkeepS, -⟩ := hfam.car
  have h0C : (0 : K) ∈ (C.R : Set K) := C.R.zero_mem
  have hτS : ∀ b ∈ S, HasCoeffsIn (C.R : Set K) (rename e (p.τ b)) := fun b hb =>
    hasCoeffsIn_rename e h0C fun d => hle (hSR (hkeepS b hb d))
  let mo : MonomialOrder (Fin N) := MonomialOrder.degLex
  obtain ⟨hxN, -, hprime, -, -⟩ := hRS.mon C
  have hιmul : ∀ (F₁ F₂ : MvPowerSeries (Fin N) K) (h₁ : F₁ ∈ boundedAlgebraicSeriesAlgebra η (Fin N)) (h₂ : F₂ ∈ boundedAlgebraicSeriesAlgebra η (Fin N)),
      ι ⟨F₁ * F₂, mul_mem h₁ h₂⟩ = ι ⟨F₁, h₁⟩ * ι ⟨F₂, h₂⟩ := fun F₁ F₂ h₁ h₂ => map_mul ι ⟨F₁, h₁⟩ ⟨F₂, h₂⟩
  have hιC : ∀ c : K, ι ⟨MvPowerSeries.C c, C_mem_boundedAlgebraicSeriesAlgebra hR c⟩ = P c := fun c => hι.1 c _
  have hK : ∀ (f c : K) (hF : rename e (p.τ f) * MvPowerSeries.C c ∈ boundedAlgebraicSeriesAlgebra η (Fin N)), ι ⟨_, hF⟩ ∈ H.S →
      ∃ H' G' : MvPowerSeries (Fin N) K, HasCoeffsIn (C.R : Set K) H' ∧ HasUnitCoeff C.R H' ∧ HasCoeffsIn (C.R : Set K) G' ∧
        H' * (rename e (p.τ f) * MvPowerSeries.C c) = G' := fun f c hF hl =>
    exists_hasUnitCoeff_mul_eq_of_mem_localHenselization η P L a R₀ S p e C C' hB hiso himg hG hcen hM hfam hle hrel ι hι f c hF (H.mem_subalgebra_iff.1 hl)
  have hkeep : PreservesCoeffs p.τ (C.R : Set K) := by
    intro f hf
    obtain ⟨b, hbS, hbM, hfb⟩ := hDen.2 f hf
    have hPb := ((hDM η P L C C' hiso himg hrel).1 b).1 hbM
    obtain ⟨α, hα⟩ := hbM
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
        exact mul_inv_mem_of_isMonomial H g hgn hgS C' hCS hxS hPb)
      exact hasCoeffsIn_of_C_mul_of_unit_mul_prod_zpow mo C.x (fun i => (hxN i).1) C.x_ne hprime hH'
        (fun i => exists_coeff_div_not_mem_of_hasUnitCoeff (hxN i) (C.x_ne i) hU') α hα (by rw [hcb]; exact hτS b hbS) hG' hE'
    have hF₂ : HasCoeffsIn (C.R : Set K) (rename e (p.τ (f * b)) * MvPowerSeries.C b⁻¹) := by
      obtain ⟨H', G', hH', hU', hG', hE'⟩ := hK (f * b) b⁻¹ (mul_mem hnE hcE) (by
        rw [hιmul _ _ hnE hcE, hιC, ← hgP, map_mul P, map_mul g, map_inv₀, mul_assoc]
        exact mul_mem (hgS _ (hCS (hPR f hf))) (mul_inv_mem_of_isMonomial H g hgn hgS C' hCS hxS hPb))
      exact hasCoeffsIn_of_C_mul_of_unit_mul_prod_zpow mo C.x (fun i => (hxN i).1) C.x_ne hprime hH'
        (fun i => exists_coeff_div_not_mem_of_hasUnitCoeff (hxN i) (C.x_ne i) hU') α hα (by rw [hcb]; exact hτS _ hfb) hG' hE'
    obtain ⟨F', hF', hFF'⟩ := exists_mul_eq_one_of_constantCoeff_eq_one hF₁ (by
      rw [map_mul, constantCoeff_rename, p.id0, constantCoeff_C, mul_inv_cancel₀ hb0])
    have heq : rename e (p.τ f) = (rename e (p.τ (f * b)) * MvPowerSeries.C b⁻¹) * F' := by
      calc rename e (p.τ f) = rename e (p.τ f) * (rename e (p.τ b) * MvPowerSeries.C b⁻¹ * F') := by
            rw [hFF', mul_one]
        _ = _ := by rw [map_mul p.τ, map_mul (rename e)]; ring
    have := hasCoeffsIn_mul hF₂ hF'
    rw [← heq] at this
    exact hasCoeffsIn_of_hasCoeffsIn_rename e this
  refine ⟨hkeep, fun i => ?_⟩
  have hxR := (hxN i).1
  have hx0 := C.x_ne i
  have hxE := rename_mem_boundedAlgebraicSeriesAlgebra e hR (hrep.1 (C.x i))
  have hcE := C_mem_boundedAlgebraicSeriesAlgebra (σ := Fin N) hR (C.x i)⁻¹
  obtain ⟨hr, -, -, hxr, -, -⟩ := hrel.2
  have hPx : P (C.x i) = C'.x (Fin.cast hr.symm i) := by rw [hxr]; simp
  obtain ⟨H', G', hH', hU', hG', hE'⟩ := hK (C.x i) (C.x i)⁻¹ (mul_mem hxE hcE) (by
    rw [hιmul _ _ hxE hcE, hιC, ← hgP, map_inv₀, hPx, ← div_eq_mul_inv]; exact hxS _)
  have hU : HasCoeffsIn (C.R : Set K) (rename e (p.τ (C.x i)) * MvPowerSeries.C (C.x i)⁻¹) := by
    refine hasCoeffsIn_of_C_mul_of_prime mo hxR hx0 (hprime i) hH' (exists_coeff_div_not_mem_of_hasUnitCoeff (hxN i) hx0 hU') ?_ hG' hE'
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hx0, map_one, mul_one]
    exact hasCoeffsIn_rename e h0C (hkeep _ hxR)
  refine ⟨p.τ (C.x i) * MvPowerSeries.C (C.x i)⁻¹, hasCoeffsIn_of_hasCoeffsIn_rename e (by rw [map_mul, rename_C]; exact hU),
    by rw [map_mul, p.id0, constantCoeff_C, mul_inv_cancel₀ hx0], ?_⟩
  rw [mul_comm (p.τ (C.x i)), ← mul_assoc, ← map_mul, mul_inv_cancel₀ hx0, map_one, one_mul]

end Desingularization.SemistableReduction.CubeTranslations
