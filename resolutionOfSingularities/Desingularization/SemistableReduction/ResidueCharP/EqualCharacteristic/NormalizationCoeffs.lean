import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizationCoefficients
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TaylorExpansionStability
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.CoeffsMulPow
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.CoefficientsOnCharts
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem mapsCoeffsInto_normalization_of_fg (hB : SpecLocalizationProperties vk) (hK : KrullDomainProperty vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) [Finite σ] (τ : PowerSeriesHom vk K σ) {A : Subalgebra vk.integer K}
    (hτ : IsDeformationMap τ) (hA : A.FG) (hF : IsFractionSubalgebra A)
    (h : ∀ f ∈ A, HasCoeffsIn (GlobalPrincipalization.normalization A : Set K) (τ f)) : MapsCoeffsInto τ (GlobalPrincipalization.normalization A) := by
  classical
  obtain ⟨hch, T, hT, hTeq⟩ := hN hA hF
  choose a ha b hb hb0 hab using hF
  set d := ∏ t ∈ hT.toFinset, b t with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hb0 t
  have hdT : ∀ t ∈ T, d * t ∈ A := by
    intro t ht
    have ht' : t ∈ hT.toFinset := hT.mem_toFinset.2 ht
    rw [hd, ← Finset.mul_prod_erase _ _ ht']
    have hbt : b t * t = a t := by
      have e := hab t
      rw [eq_div_iff (hb0 t)] at e
      rw [mul_comm]; exact e
    rw [mul_comm (b t), mul_assoc, hbt]
    exact A.mul_mem (Subalgebra.prod_mem _ fun t _ => hb t) (ha t)
  have hdN : ∀ y ∈ GlobalPrincipalization.normalization A, d * y ∈ A := by
    intro y hy
    rw [← SetLike.mem_coe, hTeq] at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hdT x hx
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact A.add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact A.mul_mem r.2 hx
  intro x hx
  have hD : τ d ≠ 0 := by
    intro h0; apply hd0; rw [← hτ d, h0, map_zero]
  refine hasCoeffsIn_coe_of_forall_mul_pow hB hK hN ⟨GlobalPrincipalization.normalization A, hch.1, hch.2.1, le_rfl, fun y hy =>
    ⟨y, hy, 1, Subalgebra.one_mem _, ⟨Subalgebra.one_mem _, one_ne_zero, by rw [inv_one]; exact Subalgebra.one_mem _⟩, by rw [div_one]⟩⟩
    hch.2.2 hD fun n => ?_
  rw [← map_pow, ← map_mul]
  exact h _ (hdN _ (Subalgebra.pow_mem _ hx n))

end
end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.CoefficientsOnCharts
