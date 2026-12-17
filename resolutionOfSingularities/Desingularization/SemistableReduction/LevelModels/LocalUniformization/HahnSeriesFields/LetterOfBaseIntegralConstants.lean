import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianValueSetup
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
universe u

def ExistsLetterOfBaseIntegralConsts : Prop :=
  ∀ (k K κ : Type u) [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed κ]
    (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0), (∀ f, v f = v' f) →
    (∃ r : K, r ≠ 0 ∧ v' r < 1) →
    ∀ (n : ℕ) (U₀ : MvPolynomial (Fin n) v'.integer)
      (B : EvalOnClosure.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) (A : Finset K),
      GeneratesByIntegral v' k A → (∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f)) →
      ∀ α : Fin n → k, (∀ i, v' (algebraMap k K (α i)) ≤ 1) →
        v' (eval (fun i => algebraMap k K (α i)) (map v'.integer.subtype U₀)) = 1 →
        ∃ ℓ : EntireLetter k v' (AbsorbingWords.RealHahnSeriesField κ) 1, ∀ (P : K →ₐ[k] AbsorbingWords.RealHahnSeriesField κ) (s : Fin 1 → AbsorbingWords.RealHahnSeriesField κ)
          (h : EvalOnClosure.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P
            (Fin.snoc (α := fun _ => AbsorbingWords.RealHahnSeriesField κ) (fun i => algebraMap k (AbsorbingWords.RealHahnSeriesField κ) (α i)) (s 0))),
          ℓ.act P s = B.transformedPoint h

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
