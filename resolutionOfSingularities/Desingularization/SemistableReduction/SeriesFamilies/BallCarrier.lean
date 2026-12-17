import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
import Desingularization.SemistableReduction.SeriesFamilies.EvalCAndTau
import Desingularization.SemistableReduction.SeriesFamilies.AdjoinTauAndC
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CarrierOfBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : LocalPresentation k K} {A A₀ : Subalgebra k K}
  {ι : Type} (v : ι → K) (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hA0A : A₀ ≤ A)
  (hv : ∀ b, p.τ (v b) = C (v b)) (hadj : IntermediateField.adjoin k ((A₀ : Set K) ∪ Set.range v) = ⊤)
include hfrac hA0A hv hadj

theorem exists_mul_adjoinCAndTau_mem_adjoinTauAndC : ∀ b ∈ adjoinCAndTau p A A₀, ∃ n ∈ adjoinTauAndC p A A₀, ∃ d ∈ adjoinTauAndC p A A₀, d ≠ 0 ∧ d * b = n := by
  have hC : ∀ f : K, (C f : MvPowerSeries (Fin p.N) K) ∈ fractionSubalgebra (adjoinTauAndC p A A₀) := fun f =>
    mem_fractionSubalgebra_of_adjoin_eq_top (constantAlgHom (k := k)) (adjoinTauAndC p A A₀) _ hadj (by
      rintro g (hg | ⟨b, rfl⟩)
      · exact le_fractionSubalgebra _ (C_mem_adjoinTauAndC p A A₀ hg)
      · show C (v b) ∈ fractionSubalgebra _
        rw [← hv b]
        exact mem_fractionSubalgebra_of_eq_div p.τ A (adjoinTauAndC p A A₀) hfrac (fun a ha => expand_mem_adjoinTauAndC p A A₀ ha) (v b)) f
  have hle : adjoinCAndTau p A A₀ ≤ fractionSubalgebra (adjoinTauAndC p A A₀) := by
    rw [Algebra.adjoin_le_iff]
    rintro g (((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact hC a
    · exact le_fractionSubalgebra _ (X_mem_adjoinTauAndC p A A₀ i)
    · exact le_fractionSubalgebra _ (invOnePlusMulX_mem_adjoinTauAndC p A A₀ i)
    · exact le_fractionSubalgebra _ (expand_mem_adjoinTauAndC p A A₀ (hA0A ha))
  exact fun b hb => hle hb

theorem exists_mul_adjoinTauAndC_mem_adjoinCAndTau : ∀ b ∈ adjoinTauAndC p A A₀, ∃ n ∈ adjoinCAndTau p A A₀, ∃ d ∈ adjoinCAndTau p A A₀, d ≠ 0 ∧ d * b = n := by
  have hτ : ∀ f : K, p.τ f ∈ fractionSubalgebra (adjoinCAndTau p A A₀) := fun f =>
    mem_fractionSubalgebra_of_adjoin_eq_top p.τ (adjoinCAndTau p A A₀) _ hadj (by
      rintro g (hg | ⟨b, rfl⟩)
      · exact le_fractionSubalgebra _ (expand_mem_adjoinCAndTau p A A₀ hg)
      · rw [hv b]
        exact mem_fractionSubalgebra_of_eq_div (constantAlgHom (k := k)) A (adjoinCAndTau p A A₀) hfrac (fun a ha => C_mem_adjoinCAndTau p A A₀ ha) (v b)) f
  have hle : adjoinTauAndC p A A₀ ≤ fractionSubalgebra (adjoinCAndTau p A A₀) := by
    rw [Algebra.adjoin_le_iff]
    rintro g (((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact hτ a
    · exact le_fractionSubalgebra _ (X_mem_adjoinCAndTau p A A₀ i)
    · exact le_fractionSubalgebra _ (invOnePlusMulX_mem_adjoinCAndTau p A A₀ i)
    · exact le_fractionSubalgebra _ (C_mem_adjoinCAndTau p A A₀ (hA0A ha))
  exact fun b hb => hle hb

end Desingularization.SemistableReduction.BallFamilies.CarrierOfBall

namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies.CarrierOfBall
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem carrierOfBall_of_carrierOfBirationalCharts (hA : CoeffSpanProperties k) (h2 : CarrierOfBirationalCharts k) : CarrierOfBall k := by
  intro K _ _ ι P A₀ A hPA p x v hChart hA0A hTA hKeep hT hv hadj hSex hx hFU hFT
  obtain ⟨S, hPS, hS⟩ := hSex
  exact h2 A p (adjoinCAndTau p A A₀) (adjoinTauAndC p A A₀) (evalCAndTau p A A₀) (evalTauAndC p A A₀) hChart hKeep hTA
    (evalCAndTau_isStructureMapVia hA hTA hA0A hKeep) (evalTauAndC_isStructureMapVia hA hTA hA0A hKeep)
    (evalCAndTau_formallyUnramified hA0A hTA hPA x hT hx S hPS hS hFU) (evalCAndTau_finiteType hA0A hTA hPA x hT hx S hPS hS hFT)
    (evalTauAndC_formallyUnramified hA0A hTA hPA x hT hx S hPS hS hFU) (evalTauAndC_finiteType hA0A hTA hPA x hT hx S hPS hS hFT)
    (exists_mul_adjoinCAndTau_mem_adjoinTauAndC v hChart.2.1 hA0A hv hadj) (exists_mul_adjoinTauAndC_mem_adjoinCAndTau v hChart.2.1 hA0A hv hadj)
    (evalCAndTau_affineAwayFromUnitSection hA0A hTA hPA x hT hx S hPS hS hFU hFT) (evalTauAndC_affineAwayFromUnitSection hA0A hTA hPA x hT hx S hPS hS hFU hFT)

end Desingularization.SemistableReduction.BallFamilies
