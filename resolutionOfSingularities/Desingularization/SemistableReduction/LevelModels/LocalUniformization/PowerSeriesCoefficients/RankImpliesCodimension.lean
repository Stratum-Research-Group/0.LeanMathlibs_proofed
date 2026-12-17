import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitCoefficientGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem rankConditionImpliesCodimLE_of_modelProperties (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hGam : BallFamilies.GaussPointProperties vk) (hM : CommutativeAlgebra.ModelProperties vk)
    (hI : CommutativeAlgebra.IdealSheafProperties vk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.RankConditionImpliesCodimLE vk := by
  intro K _ _ j F W V c W' hW hVW hinv hW' w hw z hz hcz m hcod
  obtain ⟨l, hl, ρ, n, u, n', u', htr, hmem, hrk⟩ := hcod
  obtain ⟨⟨η, hη, -⟩, hη2⟩ := hExistsUniqueGaussPoint K j F W V c hW hVW hinv w hw
  have hηt := (hη2 η hη).1
  obtain ⟨hWvar, -, -, -, htubeW, -⟩ := hM.var hW
  have hηX : η ∈ F.tube F.X := by
    obtain ⟨h1, h2, R, hR, hRc⟩ := hηt
    rw [← htubeW]
    exact ⟨h1, h2, R, hVW.1 hR, hRc⟩
  have fin : ∀ W'', F.IsAdmissibleBlowup W'' → z ∈ W'' → ∀ ξ ∈ W'', η.HasCenter ξ → ξ ∈ W' →
      (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w ((expansionOfList l).τ f)) → IsGenericTranslate (expansionOfList l).τ z ξ → c.CodimLE W' w m := by
    intro W'' hM'' hz'' ξ hξ'' hcξ hξ' hA hB
    obtain ⟨hvar'', -, -, hq'', -, hiff''⟩ := hM.var hM''
    have hwR := (hiff'' w.R).2 ⟨hw.1, hw.2.1⟩
    exact ⟨z, hz, hcz, l, hl, η, hη, ξ, hξ', hcξ, BoxExponents.exists_monomials_leadingCoeffsAlgIndependent hI hvar'' hq''.1 hz'' hξ'' hwR.1 hwR.2
      hcz (BoxExponents.le_of_mem_spec hB.1) hA hB htr hmem hrk⟩
  rcases hW' with rfl | ⟨J, hJinv, hJcos, rfl⟩
  · obtain ⟨-, -, ξ, hξ, hcξ⟩ := hηt
    obtain ⟨hA, hB⟩ := hGam.gen0 c hW hVW hinv w hw η hη z hz ξ hξ hcz hcξ l hl
    exact fin W hW (hVW.1 hz) ξ (hVW.1 hξ) hcξ hξ hA hB
  · have hne : V.Nonempty := by
      obtain ⟨R, hR, -⟩ := hz
      exact ⟨R, hR⟩
    obtain ⟨hQ', hJ'⟩ := hM.closeUp K j F W V J hW hVW hne hinv ⟨hJinv.1, hJinv.2.1, hJcos⟩
    have hM2 : F.IsAdmissibleBlowup (normalizedBlowup W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J)) := hM.isModel_normalizedBlowup hW hQ'
    have hsub : normalizedBlowup V J ⊆ normalizedBlowup W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J) := by
      rintro R' ⟨R, hR, j0, hj0, hj0ne, A, hA, hR'A, hdom⟩
      refine ⟨R, hVW.1 hR, j0, ?_, hj0ne, A, ?_, hR'A, hdom⟩
      · rw [hJ' R hR]; exact hj0
      · rw [hJ' R hR]; exact hA
    obtain ⟨ξ, ⟨hξ2, hcξ⟩, -⟩ := hM.centre hM2 hηX
    have hξ : ξ ∈ normalizedBlowup V J := by
      obtain ⟨R, hRW, j0, hj0, hj0ne, A, hA, hξA, hdom⟩ := hξ2
      obtain ⟨-, -, ξ₀, hξ₀, hcξ₀⟩ := hηt
      obtain ⟨R₁, -, huniq⟩ := hM.centre hW hηX
      have hRV : R ∈ V := by
        have e1 := huniq R ⟨hRW, BoxExponents.hasCenter_of_dominates hcξ hdom⟩
        have e2 := huniq ξ₀ ⟨hVW.1 hξ₀, hcξ₀⟩
        rw [e1, ← e2]
        exact hξ₀
      refine ⟨R, hRV, j0, ?_, hj0ne, A, ?_, hξA, hdom⟩
      · rw [← hJ' R hRV]; exact hj0
      · rw [← hJ' R hRV]; exact hA
    obtain ⟨hA, hB⟩ := hGam.gen c hW hVW hinv w hw η hη J hJinv hJcos z hz ξ hξ hcz hcξ l hl
    exact fin _ hM2 (hsub hz) ξ hξ2 hcξ hξ hA hB

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
