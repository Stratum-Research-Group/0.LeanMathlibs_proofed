import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.SimpleNormalCrossings.StrictLogResolution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IdealBoundedCharts
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalBoundaryVariety
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.SimpleNormalCrossingsResolution
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u

def effectiveCartierLocus {X : Scheme.{u}} (a : X.IdealSheafData) : X.Opens where
  carrier := {x | ∃ (U : X.affineOpens) (f : Γ(X, U.1)), x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧
    a.ideal U = Ideal.span {f}}
  is_open' := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U, f, hx, hf, he⟩
    exact ⟨U.1, fun y hy => ⟨U, f, hy, hf, he⟩, U.1.isOpen, hx⟩

variable (k : Type u) [Field k]

def ExistsLogRegularModelContainingSncPoints [Desingularization.LogResolution.FFiniteCharPos k] (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (F : TorusVarietyWithBoundary k K 0),
  CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F → Algebra.trdeg k K ≤ n →
  ∃ I, F.IsAdmissibleIdeal F.X I ∧ (∀ R ∈ normalizedBlowup F.X I, IsLogRegular (pullback F.X F.π) R) ∧ ∀ R ∈ F.X, IsSimpleNormalCrossingsAt F.π R → R ∈ normalizedBlowup F.X I

def ExistsTwoBlowupsRegularSncContainingSncPoints [Desingularization.LogResolution.FFiniteCharPos k] (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (F : TorusVarietyWithBoundary k K 0),
  CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F → Algebra.trdeg k K ≤ n →
  ∃ (I m : IdealSheaf k K), IsCoherentIdeal F.X I ∧ IsCoherentIdeal (normalizedBlowup F.X I) m ∧ IsNormalSeparatedVariety (normalizedBlowup F.X I) ∧
    IsNormalSeparatedVariety (normalizedBlowup (normalizedBlowup F.X I) m) ∧
    (∀ R ∈ F.X, (1 : K) ∈ F.π R → (1 : K) ∈ I R) ∧
    (∀ R ∈ normalizedBlowup F.X I, (1 : K) ∈ pullback F.X F.π R → (1 : K) ∈ m R) ∧
    (∀ R ∈ normalizedBlowup (normalizedBlowup F.X I) m, IsRegularLocalRing R) ∧
    (∀ R ∈ normalizedBlowup (normalizedBlowup F.X I) m, IsSimpleNormalCrossingsAt (pullback F.X F.π) R) ∧
    ∀ R ∈ F.X, IsSimpleNormalCrossingsAt F.π R → R ∈ normalizedBlowup (normalizedBlowup F.X I) m

def ExistsRegularSncBlowupOfNormalization (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X₀ : Scheme.{u})
  [IsIntegral X₀] [QuasiSeparatedSpace X₀] (M₀ : FunctionFieldModel X₀ k K) (hNF : NormalizationFinite k) (I₀ : X₀.IdealSheafData),
  Algebra.trdeg k K ≤ n → (∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support) →
  genericPoint X₀ ∉ I₀.support →
  ∃ J : IdealSheaf k K, IsNormalSeparatedVariety (NormalizationModels.normalizationModel M₀ hNF).space ∧ IsCoherentIdeal (NormalizationModels.normalizationModel M₀ hNF).space J ∧
    (∀ R' ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J, IsRegularLocalRing R') ∧
    (∀ R' ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J, IsSimpleNormalCrossingsAt (pullback M₀.space (M₀.idealOfSheaf I₀)) R') ∧
    (∀ R' ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J, IsPrincipalAt (pullback M₀.space (M₀.idealOfSheaf I₀)) R') ∧
    (∀ R ∈ (NormalizationModels.normalizationModel M₀ hNF).space, (1 : K) ∈ pullback M₀.space (M₀.idealOfSheaf I₀) R → (1 : K) ∈ J R) ∧
    ∀ x : X₀, IsRegularLocalRing (X₀.presheaf.stalk x) → IsPrincipalAt (M₀.idealOfSheaf I₀) (M₀.stalkSubalgebra x) →
      IsSimpleNormalCrossingsAt (M₀.idealOfSheaf I₀) (M₀.stalkSubalgebra x) → M₀.stalkSubalgebra x ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
