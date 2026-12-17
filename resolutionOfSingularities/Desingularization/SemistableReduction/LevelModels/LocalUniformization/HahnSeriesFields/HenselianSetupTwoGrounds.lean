import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianValueSetup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LetterEquivariantLipschitz
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
universe u x

def ExistsHenselianSetupTwoGrounds : Prop :=
  ∀ (k₀ k K κ : Type u) [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K]
    [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed κ] [Algebra.EssFiniteType k K]
    [CoeffsInBaseField k₀ k κ],
    ¬ (AlgebraicIndependent.matroid k₀ κ).IsRkFinite univ →
    ∀ (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0), (∀ f, v f = v' f) →
    ∀ (I : Type x) (N n : ℕ) (E : I → Type u) [∀ i, NormedField (E i)]
      [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, GaussPointFamily k (E i) v N)
      (S : MoveSystem k₀ κ (isometries k (AbsorbingWords.RealHahnSeriesField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N n), IsAttachedSystem T S →
      (∀ i, (T i).HasHenselianShape) → ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀)
      (ρ ρi : EntireLetter k v' (AbsorbingWords.RealHahnSeriesField κ) 1), PreservesGradedClass ρ → PreservesGradedClass ρi →
      (∀ b a' Q Q', Q ∈ pointsOverValuation k κ v → (T i₀).IsMove b a' Q Q' →
        Q' = (if b then ρ else ρi).act Q ![a' j₀]) →
      ∀ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)), IsBalanced sh →
      (∀ y α, IsGenericBlock k₀ (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) →
      (pointsOverValuation k κ v).Nonempty →
      ∃ (St : WordBaseData S R sh) (U₀ : MvPolynomial (Fin (M * N)) v'.integer)
        (_ : St.Ũ = map v'.integer.subtype U₀) (B' : EvalOnClosure.BaseData k κ v (rename Fin.castSucc St.Ũ))
        (A : Finset K), B'.P₀ = St.B.P₀ ∧ B'.c₀ = St.B.c₀ ∧ GeneratesByIntegral v' k A ∧
        (∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (St.B.W₀ f) ∧
          IsHenselianValue v' (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (B'.W₀ f)) ∧
        (∀ Q c (h : EvalOnClosure.IsAdmissible v (rename Fin.castSucc St.Ũ) Q c),
          (∀ h' : EvalOnClosure.IsAdmissible v (rename Fin.castSucc St.Ũ) (St.B.transformedPoint h) c, B'.transformedPoint h' = Q) ∧
          ∀ h' : EvalOnClosure.IsAdmissible v (rename Fin.castSucc St.Ũ) (B'.transformedPoint h) c, St.B.transformedPoint h' = Q) ∧
        ∀ f : K, (∀ i, ∃ χ : (Fin N → AbsorbingWords.RealHahnSeriesField κ) → AbsorbingWords.RealHahnSeriesField κ, ∀ Q ∈ pointsOverValuation k κ v, ∀ a' Q',
            (T i).IsMove true a' Q Q' → Q' f = Q f * χ a') → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
          St.B.W₀ f = St.B.P₀ f ∧ B'.W₀ f = St.B.P₀ f

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
