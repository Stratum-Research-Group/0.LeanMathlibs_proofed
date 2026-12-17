import Desingularization.SemistableReduction.EquivariantFamilies.RealizationByPointActions
import Desingularization.SemistableReduction.EquivariantFamilies.WordBaseData
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure
universe u x

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  (v' : Valuation K ℝ≥0) {n : ℕ}

noncomputable def idealMaxAndInverseDenominator (U : MvPolynomial (Fin n) v'.integer) :
    Ideal (MvPolynomial (Option (Fin n)) v'.integer) :=
  Ideal.span ({p | ∃ r : v'.integer, v' (r : K) < 1 ∧ p = C r} ∪
    {X none * rename some U - 1})

noncomputable def pointWithInverseDenominator (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ) : MvPolynomial (Option (Fin n)) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  eval₂Hom (restrictPoint Q v'.integer) fun o =>
    Option.elim o (eval₂ (restrictPoint Q v'.integer) c U)⁻¹ c

def IsHenselianValue (U : MvPolynomial (Fin n) v'.integer) (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c₀ : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (x : Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop :=
  ∃ g, Desingularization.HenselianFunctions.IsHenselianFunction (idealMaxAndInverseDenominator v' U) g ∧ x = g (pointWithInverseDenominator v' U P₀ c₀)

def IsIntegralGeneratingSet (k : Type u) [Field k] [Algebra k K] (A : Finset K) : Prop :=
  (∀ a ∈ A, v' a ≤ 1) ∧ ∀ z : K, ∃ a ∈ Algebra.adjoin k (A : Set K),
    ∃ b ∈ Algebra.adjoin k (A : Set K), b ≠ 0 ∧ z = a / b

end

def ExistsActionOfHenselianBase : Prop :=
  ∀ (k K κ : Type u) [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ] [IsAlgClosed κ]
    (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0), (∀ f, v f = v' f) →
    (∃ r : K, r ≠ 0 ∧ v' r < 1) → ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ →
    Algebra.EssFiniteType k K →
    ∀ (n : ℕ) (U₀ : MvPolynomial (Fin n) v'.integer)
      (B : SeriesEvaluationOnClosure.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) (A : Finset K),
      IsIntegralGeneratingSet v' k A → (∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f)) →
      ∀ α : Fin n → k,
        v' (eval (fun i => algebraMap k K (α i)) (map v'.integer.subtype U₀)) = 1 →
        ∃ ℓ : HenselianPointAction k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1, ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)
          (h : SeriesEvaluationOnClosure.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P
            (Fin.snoc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) (α i)) (s 0))),
          ℓ.act P s = B.transportedPoint h

def ExistsSetupWithHenselianInverse : Prop :=
  ∀ (k K κ : Type u) [Field k] [Field K] [Field κ] [Algebra k K]
    [Algebra k κ] [IsAlgClosed κ] [Algebra.EssFiniteType k K],
    ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ →
    ∀ (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0), (∀ f, v f = v' f) →
    ∀ (I : Type x) (N n : ℕ) (E : I → Type u) [∀ i, NormedField (E i)]
      [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N)
      (S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N n), IsAttachedSystem T S →
      (∀ i, (T i).IsHenselianGenerated) → ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀)
      (ρ ρi : HenselianPointAction k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1), PreservesSameGraded ρ → PreservesSameGraded ρi →
      (∀ b a' Q Q', Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → (T i₀).IsTransformedEmbedding b a' Q Q' →
        Q' = (if b then ρ else ρi).act Q ![a' j₀]) →
      ∀ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)), IsBalanced sh →
      (∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) →
      (Desingularization.AbsorbingWords.pointsOver k κ v).Nonempty →
      ∃ (St : WordBaseData S R sh) (U₀ : MvPolynomial (Fin (M * N)) v'.integer)
        (_ : St.Ũ = map v'.integer.subtype U₀) (B' : SeriesEvaluationOnClosure.BaseData k κ v (rename Fin.castSucc St.Ũ))
        (A : Finset K), B'.P₀ = St.B.P₀ ∧ B'.c₀ = St.B.c₀ ∧ IsIntegralGeneratingSet v' k A ∧
        (∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (St.B.W₀ f) ∧
          IsHenselianValue v' (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (B'.W₀ f)) ∧
        (∀ Q c (h : SeriesEvaluationOnClosure.IsAdmissible v (rename Fin.castSucc St.Ũ) Q c),
          (∀ h' : SeriesEvaluationOnClosure.IsAdmissible v (rename Fin.castSucc St.Ũ) (St.B.transportedPoint h) c, B'.transportedPoint h' = Q) ∧
          ∀ h' : SeriesEvaluationOnClosure.IsAdmissible v (rename Fin.castSucc St.Ũ) (B'.transportedPoint h) c, St.B.transportedPoint h' = Q) ∧
        ∀ f : K, (∀ i, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ a' Q',
            (T i).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a') → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
          St.B.W₀ f = St.B.P₀ f ∧ B'.W₀ f = St.B.P₀ f

end Desingularization.SemistableReduction.EquivariantActions
