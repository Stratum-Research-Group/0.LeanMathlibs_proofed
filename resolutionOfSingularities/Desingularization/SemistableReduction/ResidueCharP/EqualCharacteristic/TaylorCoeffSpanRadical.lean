import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorCoeffSpan
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u

theorem taylorCoeffSpanOfMemRadical_of_krullDomainProperty (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hN : NormalEqInterHeightOneLocalizations.{u})
    (hK : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.KrullDomainProperty vk) :
    TaylorCoeffSpanOfMemRadical vk := by
  intro K _ _ R hR σ _ τ g m hτ0 hτR hgR hg0 hgτ hmR hm0 hgm
  obtain ⟨n, hn⟩ := hgm.2
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  have hrm : (r : K) * m = g ^ n := by rw [← hr, Subalgebra.smul_def, smul_eq_mul]
  have hr0 : (r : K) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hrm
    exact pow_ne_zero n hg0 hrm.symm
  have hUR : HasCoeffsIn (R : Set K) (C g⁻¹ * τ g) := by
    intro d
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hgτ d)
    rw [coeff_C_mul, ← hs, Subalgebra.smul_def, smul_eq_mul, mul_comm (s : K) g, ← mul_assoc,
      inv_mul_cancel₀ hg0, one_mul]
    exact s.2
  have hτg : τ g = C g * (C g⁻¹ * τ g) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]
  have e1 : m * (r : K) = g ^ n := by
    rw [mul_comm]
    exact hrm
  have hab : τ m * τ (r : K) = C (m * (r : K)) * (C g⁻¹ * τ g) ^ n := by
    rw [e1, ← map_mul τ, e1, map_pow]
    conv_lhs => rw [hτg]
    rw [mul_pow, ← map_pow]
  have hx : ∀ d, coeff d (τ m) / m ∈ R := by
    intro d
    refine (hK.mem hR).mpr fun ξ hξ h1 => ?_
    exact SeriesOverSubrings.coeff_div_mem_of_isRankOneValuation h1 (hB.spec_iff.mp hξ).2.1 (hτR m hmR) (hτR _ r.2) (SeriesOverSubrings.hasCoeffsIn_pow R hUR n) (hτ0 _)
      hr0 hab d
  intro d
  show _ ∈ Submodule.span R {m}
  refine Submodule.mem_span_singleton.mpr ⟨⟨_, hx d⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul]
  exact div_mul_cancel₀ _ hm0

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
