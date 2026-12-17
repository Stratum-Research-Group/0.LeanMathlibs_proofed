import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitsInRadical
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TaylorExpansionStability
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ScalesByUnitNormal
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.CoefficientsAndScaling
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffLifting
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_inv_mul_of_isRankOneValuation (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.ValuativeCriteria vk K) (hL : CommutativeAlgebra.CoeffSpanFGOfFiniteLevel vk) (hMS : CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk) [Finite σ] (τ : PowerSeriesHom vk K σ)
    {R ξ : Subalgebra vk.integer K} {m m' : K} (hτ : IsDeformationMap τ) (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hR : IsPoint R) (hk : MapsCoeffsInto τ R)
    (hξ : ξ ∈ spec R) (hr : IsRankOneValuation ξ) (hm : m ∈ R) (hm' : m' ∈ R) (h0 : m * m' ≠ 0) (hs : ScalesByUnit R τ (m * m')) :
    HasCoeffsIn (ξ : Set K) (C m⁻¹ * τ m) := by
  have hRξ : R ≤ ξ := (hB.spec_iff.mp hξ).2.1
  obtain ⟨w, hwR, -, hwξ⟩ := hV.ofDvr hr.1 hr
  have htop : ∀ x : K, x ∈ w.R := fun x => by rw [hwR]; exact Algebra.mem_top
  have hSN : IsBoundedMulSeminorm R w.v :=
    { nonneg := w.nonneg
      zero := (w.supp 0 (htop 0)).2 (fun hu => hu.2.1 rfl)
      one := w.one
      mul := fun x _ y _ => w.mul x (htop x) y (htop y)
      add := fun x _ y _ => w.add x (htop x) y (htop y)
      le_one := fun x hx => (hwξ x).1 (hRξ hx) }
  have hm0 : m ≠ 0 := left_ne_zero_of_mul h0
  have hm'0 : m' ≠ 0 := right_ne_zero_of_mul h0
  have hF : HasCoeffsIn (R : Set K) (τ m) := hk m hm
  have hG : HasCoeffsIn (R : Set K) (τ m') := hk m' hm'
  have hmul := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity.gaussNorm_mul_and_add_le_of_coeffIdealFG hB (hL (Or.inl hR) (hMS τ hlev m) hF) (hL (Or.inl hR) (hMS τ hlev m') hG) hSN hF hG).1
  rw [← map_mul, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity.gaussNorm_eq_of_scalesByUnit hSN (R.mul_mem hm hm') hs, w.mul m (htop m) m' (htop m')] at hmul
  have hlo := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity.coeff_le_gaussNorm_and_le_one_and_nonneg hSN hF).1
  have hlo' := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity.coeff_le_gaussNorm_and_le_one_and_nonneg hSN hG).1
  have hc : ∀ f, coeff 0 (τ f) = f := fun f => by rw [coeff_zero_eq_constantCoeff_apply]; exact hτ f
  have ha0 : 0 ≤ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm w.v (τ m) := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity.coeff_le_gaussNorm_and_le_one_and_nonneg hSN hF).2.2
  have he : 0 < w.v m' := lt_of_le_of_ne (w.nonneg _) fun h =>
    ((w.supp m' (htop m')).1 h.symm) ⟨htop m', hm'0, htop _⟩
  have key : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm w.v (τ m) * w.v m' ≤ w.v m * w.v m' := by
    calc Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm w.v (τ m) * w.v m' ≤ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm w.v (τ m) * Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm w.v (τ m') := by
          refine mul_le_mul_of_nonneg_left ?_ ha0
          have := hlo' 0; rwa [hc] at this
      _ = w.v m * w.v m' := hmul.symm
  have ha : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm w.v (τ m) ≤ w.v m := le_of_mul_le_mul_right key he
  intro d
  rw [coeff_C_mul]
  apply (hwξ _).2
  rw [w.mul _ (htop _) _ (htop _)]
  have h1 : w.v m⁻¹ * w.v m = 1 := by rw [← w.mul _ (htop _) _ (htop _), inv_mul_cancel₀ hm0, w.one]
  calc w.v m⁻¹ * w.v (coeff d (τ m)) ≤ w.v m⁻¹ * w.v m := mul_le_mul_of_nonneg_left ((hlo d).trans ha) (w.nonneg _)
    _ = 1 := h1

end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.CoefficientsAndScaling
