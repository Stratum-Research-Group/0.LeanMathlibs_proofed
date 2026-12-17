import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallGeneratorsConstantRadiusEtale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallGeneratorsRadiusConstant
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {p : LocalPresentation vk K} {A A₀ : Subalgebra vk.integer K}
  {ι : Type} (v : ι → K) (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hA0A : A₀ ≤ A)
  (hv : ∀ b, p.τ (v b) = C (v b)) (hadj : IntermediateField.adjoin k ((A₀ : Set K) ∪ Set.range v) = ⊤)
include hfrac hA0A hv hadj

theorem exists_mul_mem_adjoinGensTauConst : ∀ b ∈ adjoinGensConstTau p A A₀, ∃ n ∈ adjoinGensTauConst p A A₀, ∃ d ∈ adjoinGensTauConst p A A₀, d ≠ 0 ∧ d * b = n := by
  have hC : ∀ f : K, (C f : MvPowerSeries (Fin p.N) K) ∈ fractionSubalgebra (adjoinGensTauConst p A A₀) := fun f =>
    mem_fractionSubalgebra_of_adjoin_eq_top (constAlgHom (k := k)) (adjoinGensTauConst p A A₀) _ hadj (by
      rintro g (hg | ⟨b, rfl⟩)
      · exact le_fractionSubalgebra _ (C_mem_adjoinGensTauConst p A A₀ hg)
      · show C (v b) ∈ fractionSubalgebra _
        rw [← hv b]
        exact mem_fractionSubalgebra_of_forall_eq_div p.τ A (adjoinGensTauConst p A A₀) hfrac (fun a ha => expansion_mem_adjoinGensTauConst p A A₀ ha) (v b)) f
  have : adjoinGensConstTau p A A₀ ≤ fractionSubalgebra (adjoinGensTauConst p A A₀) := by
    rw [Algebra.adjoin_le_iff]
    rintro g (((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact hC a
    · exact le_fractionSubalgebra _ (X_mem_adjoinGensTauConst p A A₀ i)
    · exact le_fractionSubalgebra _ (invOnePlusMulX_mem_adjoinGensTauConst p A A₀ i)
    · exact le_fractionSubalgebra _ (expansion_mem_adjoinGensTauConst p A A₀ (hA0A ha))
  exact fun b hb => this hb

theorem exists_mul_mem_adjoinGensConstTau : ∀ b ∈ adjoinGensTauConst p A A₀, ∃ n ∈ adjoinGensConstTau p A A₀, ∃ d ∈ adjoinGensConstTau p A A₀, d ≠ 0 ∧ d * b = n := by
  have hτ : ∀ f : K, p.τ f ∈ fractionSubalgebra (adjoinGensConstTau p A A₀) := fun f =>
    mem_fractionSubalgebra_of_adjoin_eq_top p.τ (adjoinGensConstTau p A A₀) _ hadj (by
      rintro g (hg | ⟨b, rfl⟩)
      · exact le_fractionSubalgebra _ (expansion_mem_adjoinGensConstTau p A A₀ hg)
      · rw [hv b]
        exact mem_fractionSubalgebra_of_forall_eq_div (constAlgHom (k := k)) A (adjoinGensConstTau p A A₀) hfrac (fun a ha => C_mem_adjoinGensConstTau p A A₀ ha) (v b)) f
  have : adjoinGensTauConst p A A₀ ≤ fractionSubalgebra (adjoinGensConstTau p A A₀) := by
    rw [Algebra.adjoin_le_iff]
    rintro g (((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact hτ a
    · exact le_fractionSubalgebra _ (X_mem_adjoinGensConstTau p A A₀ i)
    · exact le_fractionSubalgebra _ (invOnePlusMulX_mem_adjoinGensConstTau p A A₀ i)
    · exact le_fractionSubalgebra _ (C_mem_adjoinGensConstTau p A A₀ (hA0A ha))
  exact fun b hb => this hb

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall

namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem carrierOfBall_of_carrierOfBirationalCharts (hA : CoeffSpanProperties vk) (h2 : CarrierOfBirationalCharts vk) : CarrierOfBall vk := by
  intro K _ _ ι P A₀ A hPA p x v hChart hA0A hTA hKeep hT hv hadj hSex hx hFU hFT
  obtain ⟨S, hPS, hS⟩ := hSex
  exact h2 A p (adjoinGensConstTau p A A₀) (adjoinGensTauConst p A A₀) (polyToAdjoinConstTau p A A₀) (polyToAdjoinTauConst p A A₀) hChart hKeep hTA
    (isStructureMapThrough_polyToAdjoinConstTau hA hTA hA0A hKeep) (isStructureMapThrough_polyToAdjoinTauConst hA hTA hA0A hKeep)
    (formallyUnramified_polyToAdjoinConstTau hA0A hTA hPA x hT hx S hPS hS hFU) (finiteType_polyToAdjoinConstTau hA0A hTA hPA x hT hx S hPS hS hFT)
    (formallyUnramified_polyToAdjoinTauConst hA0A hTA hPA x hT hx S hPS hS hFU) (finiteType_polyToAdjoinTauConst hA0A hTA hPA x hT hx S hPS hS hFT)
    (exists_mul_mem_adjoinGensTauConst v hChart.2.1 hA0A hv hadj) (exists_mul_mem_adjoinGensConstTau v hChart.2.1 hA0A hv hadj)
    (isAffineAwayFromSeries_polyToAdjoinConstTau hA0A hTA hPA x hT hx S hPS hS hFU hFT) (isAffineAwayFromSeries_polyToAdjoinTauConst hA0A hTA hPA x hT hx S hPS hS hFU hFT)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
