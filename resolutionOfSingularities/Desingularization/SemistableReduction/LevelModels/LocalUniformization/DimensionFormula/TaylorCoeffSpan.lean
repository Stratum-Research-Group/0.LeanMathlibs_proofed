import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.RankOneValuation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GaussLemmaPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace SeriesOverSubrings
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def seriesOver (O : Subalgebra vk.integer K) {σ : Type} (F : MvPowerSeries σ K) (h : HasCoeffsIn (O : Set K) F) :
    MvPowerSeries σ O := fun d => ⟨coeff d F, h d⟩

theorem map_seriesOver (O : Subalgebra vk.integer K) {σ : Type} (F : MvPowerSeries σ K) (h : HasCoeffsIn (O : Set K) F) :
    MvPowerSeries.map (algebraMap O K) (seriesOver O F h) = F := by
  ext d; rw [coeff_map]; rfl

theorem hasCoeffsIn_map_algebraMap (O : Subalgebra vk.integer K) {σ : Type} (F : MvPowerSeries σ O) :
    HasCoeffsIn (O : Set K) (MvPowerSeries.map (algebraMap O K) F) := by
  intro d; rw [coeff_map]; exact (coeff d F).2

theorem hasCoeffsIn_pow (O : Subalgebra vk.integer K) {σ : Type} {F : MvPowerSeries σ K}
    (hF : HasCoeffsIn (O : Set K) F) (n : ℕ) : HasCoeffsIn (O : Set K) (F ^ n) := by
  rw [← map_seriesOver O F hF, ← map_pow]; exact hasCoeffsIn_map_algebraMap O _

theorem coeff_div_mem_of_isRankOneValuation {R ξ : Subalgebra vk.integer K} (hξ : IsRankOneValuation ξ) (hRξ : R ≤ ξ)
    {σ : Type} [Finite σ] {a b V : MvPowerSeries σ K} {m m' : K} (ha : HasCoeffsIn (R : Set K) a)
    (hb : HasCoeffsIn (R : Set K) b) (hV : HasCoeffsIn (R : Set K) V)
    (hbm : constantCoeff b = m') (hm' : m' ≠ 0) (hab : a * b = C (m * m') * V) :
    ∀ d, coeff d a / m ∈ ξ := by
  obtain ⟨w, hw⟩ := Desingularization.SemistableReduction.LevelSubrings.RankOneValuation.exists_real_valuation_mem_iff_le_one ξ hξ.1 hξ.2.1 hξ.2.2
  intro d
  have h := Desingularization.SemistableReduction.LevelSubrings.mvPowerSeries_gauss_lemma w a b 1 1 (w (m * m')) (fun d => (hw _).mp (hRξ (ha d)))
    (fun d => (hw _).mp (hRξ (hb d)))
    (fun n => by
      rw [hab, coeff_C_mul, map_mul w (m * m')]
      exact mul_le_of_le_one_right' ((hw _).mp (hRξ (hV n)))) d 0
  rw [coeff_zero_eq_constantCoeff_apply, hbm, map_mul] at h
  have hp : 0 < w m' := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr hm')
  have h2 : w (coeff d a) ≤ w m := le_of_mul_le_mul_right h hp
  rw [hw, map_div₀]
  exact div_le_one_of_le₀ h2 zero_le

end SeriesOverSubrings

theorem taylorCoeffSpanOfMemRadical_of_krullDomainProperty (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hN : NormalEqInterHeightOneLocalizations.{u})
    (hK : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.KrullDomainProperty vk) :
    TaylorCoeffSpanOfMemRadical vk := by
  intro K _ _ R hR σ _ τ g m hτ0 hτR hgR hg0 hgτ hmR hm0 hgm
  obtain ⟨n, hn⟩ := hgm.2
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  have hrm : (r : K) * m = g ^ n := by rw [← hr, Subalgebra.smul_def, smul_eq_mul]
  have hr0 : (r : K) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hrm; exact pow_ne_zero n hg0 hrm.symm
  have hUR : HasCoeffsIn (R : Set K) (C g⁻¹ * τ g) := by
    intro d; obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hgτ d)
    rw [coeff_C_mul, ← hs, Subalgebra.smul_def, smul_eq_mul, mul_comm (s : K) g, ← mul_assoc,
      inv_mul_cancel₀ hg0, one_mul]
    exact s.2
  have hτg : τ g = C g * (C g⁻¹ * τ g) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]
  have e1 : m * (r : K) = g ^ n := by rw [mul_comm]; exact hrm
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

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
