import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerMultipleCoefficients
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TaylorExpansionStability
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.CoefficientsOnCharts
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u

section
variable {K : Type u} [Field K] {σ : Type}

theorem mem_of_forall_mul_pow_mem {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] (hB : SpecLocalizationProperties vk) (hK : KrullDomainProperty vk)
    (hNF : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) {N : Subalgebra vk.integer K}
    (hN : ∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A N) (hNn : IsNormal N)
    {c x : K} (hc : c ≠ 0) (h : ∀ n : ℕ, c * x ^ n ∈ N) : x ∈ N := by
  obtain ⟨A, hAfg, hAfr, hAN⟩ := hN
  have hC := (hNF hAfg hAfr).1
  refine hB.mem_local.2 fun R hR => ?_
  have hRpt : IsPoint R := ⟨GlobalPrincipalization.normalization A, hC, mem_spec_normalization_of_isLocalizationOf hB hAN hNn hR⟩
  exact (hK.mem hRpt).2 fun ξ hξ hr => mem_of_forall_mul_pow_mem_of_isRankOneValuation hr hc fun n => (hB.spec_iff.1 hξ).2.1 ((hB.spec_iff.1 hR).2.1 (h n))

theorem hasCoeffsIn_coe_of_forall_mul_pow {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] [Finite σ] (hB : SpecLocalizationProperties vk) (hK : KrullDomainProperty vk)
    (hNF : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) {N : Subalgebra vk.integer K} {D F : MvPowerSeries σ K}
    (hN : ∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A N) (hNn : IsNormal N) (hD : D ≠ 0)
    (h : ∀ n : ℕ, HasCoeffsIn (N : Set K) (D * F ^ n)) : HasCoeffsIn (N : Set K) F := by
  by_contra hF
  obtain ⟨c, x, hc, hx, hcx⟩ := exists_mul_pow_mem_of_not_hasCoeffsIn N.toSubring hD hF h
  exact hx (mem_of_forall_mul_pow_mem hB hK hNF hN hNn hc hcx)

end
end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.CoefficientsOnCharts
