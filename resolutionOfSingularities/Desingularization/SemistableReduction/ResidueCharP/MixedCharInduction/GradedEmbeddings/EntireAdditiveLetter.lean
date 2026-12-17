import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding IsGoodShiftRadius PreservesGradedClass RealHahnSeriesField AreInverseLetters IsCoordShift StartingFamilyData
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

section
variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]

def PreservesGradedClass {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {e : ℕ}
    (ℓ : EntireLetter k v (OfResidueField κ) e) : Prop :=
  ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → HasSameLeadingTerms P (ℓ.act P s)

def IsInverseLetter {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {e : ℕ}
    (ℓ ℓi : EntireLetter k v (OfResidueField κ) e) : Prop :=
  ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → ℓi.act (ℓ.act P s) s = P ∧ ℓ.act (ℓi.act P s) s = P

variable {K : IntermediateField k (OfResidueField κ)} {N : ℕ} {a : Fin N → OfResidueField κ}

structure EntireAdditiveLetterData (Φ : ParameterFamily K a) (j₀ : Fin N) where
  ℓ : EntireLetter k (restrictValuation (normValuation (OfResidueField κ)) K) (OfResidueField κ) 1
  ℓi : EntireLetter k (restrictValuation (normValuation (OfResidueField κ)) K) (OfResidueField κ) 1
  act_eq : ∀ b a' Q Q', PreservesValuation (normValuation (OfResidueField κ)) Q → Φ.IsTranslate b a' Q Q' →
    Q' = (if b then ℓ else ℓi).act Q ![a' j₀]
  gr : PreservesGradedClass ℓ
  inv : IsInverseLetter ℓ ℓi
  add : ∀ P s t, PreservesValuation (normValuation (OfResidueField κ)) P → ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
    IsClose (ℓ.act (ℓ.act P ![t]) ![s]) (ℓ.act P ![s + t])
  ne : ¬ IsClose K.val (ℓ.act K.val ![a j₀])

def IsChartTranslate (C : ValuationChart (normValuation (OfResidueField κ)) K) (j : Fin C.c) (P : K →ₐ[k] OfResidueField κ) (b : OfResidueField κ)
    (Q : K →ₐ[k] OfResidueField κ) : Prop :=
  (∀ f : K, (f : OfResidueField κ) ∈ C.R → ‖Q f - P f‖ < 1) ∧
    ∀ i (f : K), (f : OfResidueField κ) = C.coord i → Q f = P f + if i = Sum.inr (Sum.inl j) then b else 0

def ShiftDiscInSameGradedClass (C : ValuationChart (normValuation (OfResidueField κ)) K) (j : Fin C.c) (r : ℝ≥0) : Prop :=
  ∀ P b, PreservesValuation (normValuation (OfResidueField κ)) P → ‖b‖₊ ≤ r → ∃ Q, IsChartTranslate C j P b Q ∧ HasSameLeadingTerms P Q

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
