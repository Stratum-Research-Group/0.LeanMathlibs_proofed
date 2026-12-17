import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SaturatedMonomialChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LaurentMonomialGeneration
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart (laurentMonomial)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart (saturation)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

noncomputable def laurentMonomial {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K')
    (q : (Fin c.n → ℤ) × (Fin l → ℤ)) : K' :=
  coordinateMonomial (K' := K') c q.1 * Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart.laurentMonomial v q.2

def saturatedMonomialAlgebra {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K')
    (M0 : AddSubmonoid ((Fin c.n → ℤ) × (Fin l → ℤ))) : Subalgebra k K' :=
  Algebra.adjoin k (((mapToExtensionField (K' := K') c.A : Subalgebra k K') : Set K') ∪ {f | ∃ q ∈ saturation M0, f = laurentMonomial c v q})
end

variable (k : Type u) [CommRing k]

def MonomialChartIntegrallyClosed : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (v : Fin l → K'),
  F₀.p = p → (∀ R ∈ F₀.X, IsStrictNormalCrossingsPrincipal F₀.π R) → AlgebraicIndependent K v → IntermediateField.adjoin K (Set.range v) = ⊤ →
  ∀ (c : ZariskiChart p F₀.π F₀.X) (M0 : AddSubmonoid ((Fin c.n → ℤ) × (Fin l → ℤ))), M0.FG →
    (∀ q ∈ M0, ∀ i, i ∉ c.C.xs → q.1 i = 0) → (∀ i ∈ c.C.xs, ((Pi.single i 1 : Fin c.n → ℤ), (0 : Fin l → ℤ)) ∈ M0) →
    ∀ x : K', IsIntegral (saturatedMonomialAlgebra c v M0) x → x ∈ saturatedMonomialAlgebra c v M0

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
