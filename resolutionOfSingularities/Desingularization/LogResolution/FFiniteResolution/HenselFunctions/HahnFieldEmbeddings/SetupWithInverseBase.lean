import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AttachedSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.HahnFieldEmbeddings.HenselianValues
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {k g K κ I : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ} {N nS : ℕ}
  (S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N nS) {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ} (sh : List (((I × Bool) × Fin M) ⊕ Bool))

structure ClassMapData where
  Ũ : MvPolynomial (Fin (M * N)) K
  B : GaussBase k κ v (rename Fin.castSucc Ũ)
  α₀ : Fin (M * N) → κ
  t₀ : κ
  hc₀ : B.c₀ = constParams α₀ t₀
  hP₀ : B.P₀ ∈ Desingularization.AbsorbingWords.pointsOver k κ v
  hW₀ : B.W₀ ∈ Desingularization.AbsorbingWords.pointsOver k κ v
  gP₀ : HasResidueMap ι₀ B.P₀
  gW₀ : HasResidueMap ι₀ B.W₀
  gen : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (Desingularization.AbsorbingWords.residueFieldImage B.P₀) (Fin.snoc (α := fun _ => κ) α₀ t₀)
  hev : pointClass v B.W₀ hW₀ gW₀ = S.evalShape R sh (fun i j => α₀ (finProdFinEquiv (i, j))) t₀ (pointClass v B.P₀ hP₀ gP₀)

end

def IsIntegralGeneratingSet {K : Type*} [Field K] (v' : Valuation K ℝ≥0) (g : Type*) [Field g] [Algebra g K] (A : Finset K) : Prop :=
  (∀ a ∈ A, v' a ≤ 1) ∧ ∀ z : K, ∃ a ∈ Algebra.adjoin g (A : Set K), ∃ b ∈ Algebra.adjoin g (A : Set K),
    b ≠ 0 ∧ z = a / b

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
