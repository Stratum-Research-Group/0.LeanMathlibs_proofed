import Desingularization.LogResolution.LocalizedFrames.LocalizedFrame
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LocalizedFrames.LogBlowupWallIdeals
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.TorusFamilies.PowerSeriesDeformations
import Desingularization.LogResolution.PresentationChains.BallPresentationsTorification
import Desingularization.LogResolution.LocalPrincipalization.StandingHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
open MvPowerSeries AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.RatioRegionExtension

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsFormalLawOver (A : Subalgebra k K) {N : ℕ} (m : Fin N → MvPowerSeries (Fin N ⊕ Fin N) K) : Prop :=
  ∀ i, CoeffsIn A (m i) ∧ constantCoeff (m i) = 0 ∧
    subst (Sum.elim (fun l => (X l : MvPowerSeries (Fin N) K)) (fun _ => 0)) (m i) = X i ∧
    subst (Sum.elim (fun _ => 0) (fun l => (X l : MvPowerSeries (Fin N) K))) (m i) = X i

def IsExpansionGroupLaw (p : Presentation k K) (m : Fin p.N → MvPowerSeries (Fin p.N ⊕ Fin p.N) K) : Prop :=
  ∀ f, expandTwice p.τ p.τ f = subst m (p.τ f)

def IsAlgebraicWithInverse (p : Presentation k K) (A : Subalgebra k K) (g : K)
    (m : Fin p.N → MvPowerSeries (Fin p.N ⊕ Fin p.N) K) : Prop :=
  g ∈ A ∧ ∃ (B : Subalgebra k (MvPowerSeries (Fin p.N) K)) (s t : MvPolynomial (Fin p.N) A →+* B),
    (∀ b ∈ B, CoeffsIn A b) ∧ (∀ i, (s (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i) ∧
    (∀ i, (t (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i) ∧
    (∀ a : A, (s (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = C (a : K)) ∧
    (∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = p.τ a) ∧ s.Etale ∧ t.Etale ∧
    (∀ q : Ideal B, q.IsPrime → (∀ b : B, (b : MvPowerSeries (Fin p.N) K) = C g → b ∈ q) → ∀ b : B,
      (∃ n d, s d ∉ q ∧ s d * b - s n ∈ q) ∧ (∃ n d, t d ∉ q ∧ t d * b - t n ∈ q)) ∧
    ∃ ι : Fin p.N → B, ∀ i, constantCoeff (ι i : MvPowerSeries (Fin p.N) K) = 0 ∧
      subst (Sum.elim (fun l => (X l : MvPowerSeries (Fin p.N) K))
        (fun l => (ι l : MvPowerSeries (Fin p.N) K))) (m i) = 0

def IsAlgebraicLaw (A : Subalgebra k K) (g : K) {N : ℕ} (m : Fin N → MvPowerSeries (Fin N ⊕ Fin N) K) :
    Prop :=
  ∃ (B₂ : Subalgebra k (MvPowerSeries (Fin N ⊕ Fin N) K))
    (s₂ : MvPolynomial (Fin N ⊕ Fin N) A →+* B₂),
    (∀ b ∈ B₂, CoeffsIn A b) ∧
    (∀ i, (s₂ (MvPolynomial.X i) : MvPowerSeries (Fin N ⊕ Fin N) K) = X i) ∧
    (∀ a : A, (s₂ (MvPolynomial.C a) : MvPowerSeries (Fin N ⊕ Fin N) K) = C (a : K)) ∧ s₂.Etale ∧
    (∀ i, ∃ b : B₂, (b : MvPowerSeries (Fin N ⊕ Fin N) K) = m i) ∧
    ∀ q : Ideal B₂, q.IsPrime →
      (∀ b : B₂, (b : MvPowerSeries (Fin N ⊕ Fin N) K) = C g → b ∈ q) → ∀ b : B₂,
        ∃ n d, s₂ d ∉ q ∧ s₂ d * b - s₂ n ∈ q

structure AbstractPresentationFamily (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) where
  ι : Type
  fin : Finite ι
  A : ι → Subalgebra k K
  p : ι → Presentation k K
  law : ∀ i, Fin (p i).N → MvPowerSeries (Fin (p i).N ⊕ Fin (p i).N) K
  g : ι → K
  chart : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ Desingularization.LogRegularModels.spec (A i) ⊆ V ∧ IsExpansionGroupLaw (p i) (law i) ∧ IsFormalLawOver (A i) (law i) ∧
    (g i = 0 ∨ ∀ R ∈ Desingularization.LogRegularModels.spec (A i), g i ∈ Desingularization.LogRegularModels.monomials π R) ∧ IsAlgebraicWithInverse (p i) (A i) (g i) (law i) ∧
      IsAlgebraicLaw (A i) (g i) (law i)
  cover : ∀ R ∈ V, ∃ i, R ∈ Desingularization.LogRegularModels.spec (A i)
  compat : ∀ i l, ∀ R ∈ Desingularization.LogRegularModels.spec (A i) ∩ Desingularization.LogRegularModels.spec (A l), Desingularization.LogRegularModels.radical R {g i} = Desingularization.LogRegularModels.radical R {g l} ∧
    ∃ c, IsReparametrization R c ∧ ∀ f, (p l).τ f = subst c ((p i).τ f)

namespace AbstractPresentationFamily
variable {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (M : AbstractPresentationFamily V π)
def presentationsAt (R : Subalgebra k K) : Set (Presentation k K) :=
  {p | ∃ i, p = M.p i ∧ ∃ R₀ ∈ Desingularization.LogRegularModels.spec (M.A i), Desingularization.LogRegularModels.Dominates R R₀}
def IsStable (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ R ∈ W, ∀ p ∈ M.presentationsAt R, ∀ f ∈ J R, CoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (J R)) (p.τ f)
end AbstractPresentationFamily

structure TorusAbstractFamilyChain {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (V : Desingularization.LogRegularModels.Model k K) where
  tor : Presentation k K
  isTor : IsTorusPresentation F.G tor
  M1 : AbstractPresentationFamily V (Desingularization.LogRegularModels.pullback F.X F.π)
  M : List (PresentationFamily V)
  πst1 : M1.IsStable V (Desingularization.LogRegularModels.pullback F.X F.π)
  πst : ∀ m ∈ M, m.IsStable V (Desingularization.LogRegularModels.pullback F.X F.π)
  rad : ∀ m ∈ M, ∀ i, (m.p i).T = 0 ∨ ∀ R ∈ Desingularization.LogRegularModels.spec (m.A i), (m.p i).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R
  commT1 : ∀ R ∈ V, ∀ q ∈ M1.presentationsAt R, PresentationsCommute R tor q
  commT : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, PresentationsCommute R tor q
  comm1 : ∀ m ∈ M, ∀ R ∈ V, ∀ p ∈ M1.presentationsAt R, ∀ q ∈ m.presentationsAt R, PresentationsCommute R p q
  comm : M.Pairwise fun m m' => ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, PresentationsCommute R p q
  unit1 : ∀ R ∈ V, ∀ i, (∃ R₀ ∈ Desingularization.LogRegularModels.spec (M1.A i), Desingularization.LogRegularModels.Dominates R R₀) → Desingularization.LogRegularModels.IsUnitIn R (M1.g i) →
    IsLogSubmersive (Desingularization.LogRegularModels.pullback F.X F.π) R (wordSeries [tor, M1.p i])
  unit : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, Desingularization.LogRegularModels.IsUnitIn R q.T →
    IsLogSubmersive (Desingularization.LogRegularModels.pullback F.X F.π) R (wordSeries [tor, q])

structure LocalizedPairWithTorusChain (k : Type u) [Field k] where
  K : Type u
  [instFieldFunctionField : Field K]
  [instAlgebraFunctionField : Algebra k K]
  j : ℕ
  F : Desingularization.LogRegularModels.TorusInvariantPair k K j
  c : TorusAbstractFamilyChain F F.X
  pp : IsUniformizerPrincipal F

attribute [instance] LocalizedPairWithTorusChain.instFieldFunctionField LocalizedPairWithTorusChain.instAlgebraFunctionField

end Desingularization.LogResolution.ExistenceOfResolution.RatioRegionExtension
