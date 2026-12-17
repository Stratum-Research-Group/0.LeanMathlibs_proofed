import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.SetupWithInverseBase
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u x

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
  [Algebra k κ] {ι₀ : g →ₐ[k] κ}

def HasPointLetters {I : Type*} {v : AbsoluteValue K ℝ} (v' : Valuation K ℝ≥0) {N n : ℕ} {E : I → Type*}
    [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N) (i₀ : I)
    (S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N n) (M : ℕ)
    (u : ∀ y₀ : PointClassOver K v ι₀, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀)))
    (h : ∀ y₀ : PointClassOver K v ι₀, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀) (ω : K) : Prop :=
  ∀ α : Fin (M * N) → K, (∀ i, α i ∈ IntermediateField.adjoin k ({ω} : Set K)) →
    (∀ i, v' (α i) ≤ 1) →
    (∀ P (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (gP : HasResidueMap ι₀ P),
      MvPolynomial.aeval (fun i => (P (α i)).coeff 0) (u (pointClass v P hP gP)) ≠ 0) →
    ∃ ℓ ℓi : ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1, PreservesResidueClass ℓ ∧ PreservesResidueClass ℓi ∧ IsInversePointMap ℓ ℓi ∧
      (ℓ.gr = (algebraMap g K).fieldRange ∧ ℓi.gr = (algebraMap g K).fieldRange) ∧
      (∀ P hP gP (s : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖s‖ ≤ 1 → ∃ hQ gQ,
        ((h (pointClass v P hP gP) (fun i => (P (α i)).coeff 0) (s.coeff 0)).1 ⟨pointClass v P hP gP, rfl⟩).1 =
          pointClass v (ℓ.act P ![s]) hQ gQ) ∧
      ∀ f : K, (∀ i, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ a' Q',
          (T i).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a') → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
        ∀ P ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ s, (∀ i, ‖s i‖ ≤ 1) → ℓ.act P s f = P f ∧ ℓi.act P s f = P f

end

def ExistsLetterOfBase : Prop :=
  ∀ (k g K κ : Type u) [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
    [IsScalarTower k g K] [Algebra k κ] [IsAlgClosed κ] [Algebra.EssFiniteType g K]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (tay : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) (ι₀ : g →ₐ[k] κ),
    Cardinal.lift.{u} (max (Cardinal.mk K) Cardinal.aleph0) < Cardinal.lift.{u} (Cardinal.mk κ) →
    ∀ (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0), (∀ f, v f = v' f) →
    (∃ r : K, r ≠ 0 ∧ v' r < 1) →
    ∀ (n : ℕ) (U₀ : MvPolynomial (Fin n) v'.integer)
      (B : LetterSetup.GaussBase k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) (A : Finset K),
      IsIntegralGeneratingSet v' g A → (∀ f ∈ A, IsHenselianValueAt v' (algebraMap g K).fieldRange (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f)) →
      (∀ b, algebraMap g K (tay.s b) ∈ A) → HasResidueMap ι₀ B.P₀ →
      (∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖B.W₀ (algebraMap g K c) - B.P₀ (algebraMap g K c)‖ ≤ θ) →
      ∀ α : Fin n → v'.integer, v' ((eval α U₀ : v'.integer) : K) = 1 →
        ∃ ℓ : ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1, ℓ.gr = (algebraMap g K).fieldRange ∧
          ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)
          (h : LetterSetup.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P
            (Fin.snoc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => P ((α i : v'.integer) : K)) (s 0))),
          ℓ.act P s = B.pointOf h

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
