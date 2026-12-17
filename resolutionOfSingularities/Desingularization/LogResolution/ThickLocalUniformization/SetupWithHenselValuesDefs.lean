import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ExtensionWithPointLetters
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.HenselPresentationOver
open Set MvPolynomial
open scoped NNReal
namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
universe u x

def ExistsSetupWithHenselValues : Prop :=
  ∀ (k g K κ : Type u) [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
    [IsScalarTower k g K] [Algebra k κ] [IsAlgClosed κ] [Algebra.EssFiniteType g K]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (tay : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) (ι₀ : g →ₐ[k] κ),
    Cardinal.lift.{u} (max (Cardinal.mk K) Cardinal.aleph0) < Cardinal.lift.{u} (Cardinal.mk κ) →
    ∀ (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0), (∀ f, v f = v' f) → (∀ c : g, v (algebraMap g K c) ≤ 1) →
    ∀ (I : Type x) (N n : ℕ) (E : I → Type u) [∀ i, NormedField (E i)]
      [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N)
      (S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N n), Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.IsAttachedSystem T S →
      (∀ i, ∃ θ : ℝ, θ < 1 ∧ ∀ c : g,
        ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ ≤ θ) →
      (∀ i, (T i).HasHenselPresentationOver v' (algebraMap g K).fieldRange) → ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀)
      (ρ ρi : ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1), PreservesResidueClass ρ → PreservesResidueClass ρi →
      ρ.gr = (algebraMap g K).fieldRange → ρi.gr = (algebraMap g K).fieldRange →
      (∀ b a' Q Q', Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → (T i₀).IsTransformedEmbedding b a' Q Q' →
        Q' = (if b then ρ else ρi).act Q ![a' j₀]) →
      ∀ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)), IsBalancedWord sh →
      (∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) →
      (∃ P₀ ∈ Desingularization.AbsorbingWords.pointsOver k κ v, HasResidueMap ι₀ P₀) →
      ∃ (St : ClassMapData S R sh) (U₀ : MvPolynomial (Fin (M * N)) v'.integer)
        (_ : St.Ũ = map v'.integer.subtype U₀) (B' : GaussBase k κ v (rename Fin.castSucc St.Ũ))
        (A : Finset K), B'.P₀ = St.B.P₀ ∧ B'.c₀ = St.B.c₀ ∧ IsIntegralGeneratingSet v' g A ∧
        (∀ f ∈ A, IsHenselianValueAt v' (algebraMap g K).fieldRange (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (St.B.W₀ f) ∧
          IsHenselianValueAt v' (algebraMap g K).fieldRange (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (B'.W₀ f)) ∧
        (∀ Q c (h : LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) Q c),
          (∀ h' : LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) (St.B.pointOf h) c, B'.pointOf h' = Q) ∧
          ∀ h' : LetterSetup.IsAdmissible v (rename Fin.castSucc St.Ũ) (B'.pointOf h) c, St.B.pointOf h' = Q) ∧
        (∀ f : K, (∀ i, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ a' Q',
            (T i).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a') → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
          St.B.W₀ f = St.B.P₀ f ∧ B'.W₀ f = St.B.P₀ f) ∧
        (∀ b, algebraMap g K (tay.s b) ∈ A) ∧
        (∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖St.B.W₀ (algebraMap g K c) - St.B.P₀ (algebraMap g K c)‖ ≤ θ) ∧
        ∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖B'.W₀ (algebraMap g K c) - St.B.P₀ (algebraMap g K c)‖ ≤ θ

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains
