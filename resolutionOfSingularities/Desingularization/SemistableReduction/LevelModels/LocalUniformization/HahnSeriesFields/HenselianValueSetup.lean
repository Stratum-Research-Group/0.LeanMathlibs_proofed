import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BalancedWordSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.WordBaseData
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
universe u x

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)]
  (v' : Valuation K ℝ≥0) {n : ℕ}

noncomputable def denominatorIdeal (U : MvPolynomial (Fin n) v'.integer) :
    Ideal (MvPolynomial (Option (Fin n)) v'.integer) :=
  Ideal.span ({p | ∃ r : v'.integer, v' (r : K) < 1 ∧ p = C r} ∪
    {X none * rename some U - 1})

noncomputable def pointWithInverse (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] AbsorbingWords.RealHahnSeriesField κ)
    (c : Fin n → AbsorbingWords.RealHahnSeriesField κ) : MvPolynomial (Option (Fin n)) v'.integer →+* AbsorbingWords.RealHahnSeriesField κ :=
  eval₂Hom (restrictPoint Q v'.integer) fun o =>
    Option.elim o (eval₂ (restrictPoint Q v'.integer) c U)⁻¹ c

def IsHenselianValue (U : MvPolynomial (Fin n) v'.integer) (P₀ : K →ₐ[k] AbsorbingWords.RealHahnSeriesField κ) (c₀ : Fin n → AbsorbingWords.RealHahnSeriesField κ)
    (x : AbsorbingWords.RealHahnSeriesField κ) : Prop :=
  ∃ g, ValuationAtlases.IsHenselianFunction (denominatorIdeal v' U) g ∧ x = g (pointWithInverse v' U P₀ c₀)

def GeneratesByIntegral (k : Type u) [Field k] [Algebra k K] (A : Finset K) : Prop :=
  (∀ a ∈ A, v' a ≤ 1) ∧ ∀ z : K, ∃ a ∈ Algebra.adjoin k (A : Set K),
    ∃ b ∈ Algebra.adjoin k (A : Set K), b ≠ 0 ∧ z = a / b

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
