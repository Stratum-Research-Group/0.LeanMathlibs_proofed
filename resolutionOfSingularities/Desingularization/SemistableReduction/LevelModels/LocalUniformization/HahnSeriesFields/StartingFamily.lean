import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)]

def PreservesGradedClass {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {e : ℕ}
    (ℓ : EntireLetter k v (AbsorbingWords.RealHahnSeriesField κ) e) : Prop :=
  ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → HasSameLeadingTerms P (ℓ.act P s)

def AreInverseLetters {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {e : ℕ}
    (ℓ ℓi : EntireLetter k v (AbsorbingWords.RealHahnSeriesField κ) e) : Prop :=
  ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → ℓi.act (ℓ.act P s) s = P ∧ ℓ.act (ℓi.act P s) s = P

variable {K : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} {N : ℕ} {a : Fin N → AbsorbingWords.RealHahnSeriesField κ}

structure StartingFamilyData (Φ : ParameterFamily K a) (j₀ : Fin N) where
  ℓ : EntireLetter k (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (AbsorbingWords.RealHahnSeriesField κ) 1
  ℓi : EntireLetter k (restrictValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (AbsorbingWords.RealHahnSeriesField κ) 1
  act_eq : ∀ b a' Q Q', PreservesValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) Q → Φ.IsTranslate b a' Q Q' →
    Q' = (if b then ℓ else ℓi).act Q ![a' j₀]
  gr : PreservesGradedClass ℓ
  inv : AreInverseLetters ℓ ℓi
  add : ∀ P s t, PreservesValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) P → ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
    IsClose (ℓ.act (ℓ.act P ![t]) ![s]) (ℓ.act P ![s + t])
  ne : ¬ IsClose K.val (ℓ.act K.val ![a j₀])

def IsCoordShift (C : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (j : Fin C.c) (P : K →ₐ[k] AbsorbingWords.RealHahnSeriesField κ) (b : AbsorbingWords.RealHahnSeriesField κ)
    (Q : K →ₐ[k] AbsorbingWords.RealHahnSeriesField κ) : Prop :=
  (∀ f : K, (f : AbsorbingWords.RealHahnSeriesField κ) ∈ C.R → ‖Q f - P f‖ < 1) ∧
    ∀ i (f : K), (f : AbsorbingWords.RealHahnSeriesField κ) = C.coord i → Q f = P f + if i = Sum.inr (Sum.inl j) then b else 0

def IsGoodShiftRadius (C : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (j : Fin C.c) (r : ℝ≥0) : Prop :=
  ∀ P b, PreservesValuation (normValuation (AbsorbingWords.RealHahnSeriesField κ)) P → ‖b‖₊ ≤ r → ∃ Q, IsCoordShift C j P b Q ∧ HasSameLeadingTerms P Q

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
