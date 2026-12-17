import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.MonomialChartPresentation
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation

variable (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ]

def ExistsReparametrizationOfMutuallyFixing : Prop := ∀ (K : Type u) [Field K] [Algebra κ K] {r : ℕ} (C C' : MixedCoordinates K r) (T : K)
  (p p' : LocalPresentation κ K) (R : Subalgebra κ K), MixedCoordsIsPBasis κ C → MixedCoordsIsPBasis κ C' → T ≠ 0 → C.X = C'.X →
  IsMixedTaylorPresentation C T p → IsMixedTaylorPresentation C' T p' → p.PreservesSubalgebra R → p'.PreservesSubalgebra R → (∀ a, C.allCoords a ∈ R) → (∀ a, C'.allCoords a ∈ R) →
  (∀ a, CoeffsCongrMod R T (p'.τ (C.θ a)) (C.θ a)) → (∀ a, CoeffsCongrMod R T (p.τ (C'.θ a)) (C'.θ a)) →
  ∃ c, IsReparametrization R c ∧ ∀ f, p'.τ f = subst c (p.τ f)

def RationalAtOfMixedTaylorPresentation : Prop := ∀ (K : Type u) [Field K] [Algebra κ K] {j : ℕ} (F : TorusVarietyWithBoundary κ K j) (q : LocalPresentation κ K)
  (A R : Subalgebra κ K) {r : ℕ} (C : MixedCoordinates K r) (T : K), IsAffineChart A → MixedCoordsIsPBasisOfChart A C → T ∈ A → IsMixedTaylorPresentation C T q →
  R ∈ spec A → R ∈ F.X → (1 : K) ∈ F.π R → IsRationalAt (pullback F.X F.π) R q.τ
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
