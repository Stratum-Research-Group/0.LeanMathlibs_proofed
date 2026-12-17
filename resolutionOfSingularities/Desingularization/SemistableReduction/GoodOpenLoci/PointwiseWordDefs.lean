import Desingularization.SemistableReduction.EquivariantFamilies.HenselianValues
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure
universe u x

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]

def WordAtAdjoinConstantsPointwise {I : Type*} {v : AbsoluteValue K ℝ} (v' : Valuation K ℝ≥0) {N n : ℕ} {E : I → Type*}
    [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N) (i₀ : I)
    (S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N n) (M : ℕ)
    (u : ∀ y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀)))
    (h : ∀ y₀ : Desingularization.AbsorbingWords.PointClassOver k κ v, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀) (ω : K) : Prop :=
  ∀ α : Fin (M * N) → K, (∀ i, α i ∈ IntermediateField.adjoin k ({ω} : Set K)) →
    (∀ i, v' (α i) ≤ 1) →
    (∀ P (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v), MvPolynomial.aeval (fun i => (P (α i)).coeff 0) (u (Desingularization.AbsorbingWords.mkPointClassOver P hP)) ≠ 0) →
    ∃ ℓ ℓi : HenselianPointAction k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1, PreservesSameGraded ℓ ∧ PreservesSameGraded ℓi ∧ IsInverseAction ℓ ℓi ∧
      (∀ P hP (s : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖s‖ ≤ 1 → ∃ hQ,
        ((h (Desingularization.AbsorbingWords.mkPointClassOver P hP) (fun i => (P (α i)).coeff 0) (s.coeff 0)).1 ⟨Desingularization.AbsorbingWords.mkPointClassOver P hP, rfl⟩).1 =
          Desingularization.AbsorbingWords.mkPointClassOver (ℓ.act P ![s]) hQ) ∧
      ∀ f : K, (∀ i, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ a' Q',
          (T i).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a') → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
        ∀ P ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ s, (∀ i, ‖s i‖ ≤ 1) → ℓ.act P s f = P f ∧ ℓi.act P s f = P f

end

def SpecWordAtSemiInvariant : Prop :=
  ∀ (k K κ : Type u) [Field k] [Field K] [Field κ] [Algebra k K]
    [Algebra k κ] [IsAlgClosed κ] [Algebra.EssFiniteType k K],
    ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ →
    ∀ (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0), (∀ f, v f = v' f) →
    (∃ r : K, r ≠ 0 ∧ v' r < 1) →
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
      ∀ ω : K, (∀ i, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ a' Q',
          (T i).IsTransformedEmbedding true a' Q Q' → Q' ω = Q ω * χ a') → (T i₀).Φ ((T i₀).ι ω) = (T i₀).ι ω →
      ∃ u h, ExtendsEquivariantly S R sh u h ∧ WordAtAdjoinConstantsPointwise v' T i₀ S M u h ω

def ExistsLetterOfBaseAtIntegerConstants : Prop :=
  ∀ (k K κ : Type u) [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ] [IsAlgClosed κ]
    (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0), (∀ f, v f = v' f) →
    (∃ r : K, r ≠ 0 ∧ v' r < 1) → ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ →
    Algebra.EssFiniteType k K →
    ∀ (n : ℕ) (U₀ : MvPolynomial (Fin n) v'.integer)
      (B : SeriesEvaluationOnClosure.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) (A : Finset K),
      IsIntegralGeneratingSet v' k A → (∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f)) →
      ∀ α : Fin n → v'.integer, v' ((eval α U₀ : v'.integer) : K) = 1 →
        ∃ ℓ : HenselianPointAction k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1, ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)
          (h : SeriesEvaluationOnClosure.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P
            (Fin.snoc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => P ((α i : v'.integer) : K)) (s 0))),
          ℓ.act P s = B.transportedPoint h

end Desingularization.SemistableReduction.EquivariantActions
