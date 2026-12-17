import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.CenterExtension
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.ChildChartIdeals
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.MonomialInverses
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.SeparatedGenerators
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.SquareDescent
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.degreeZero_side {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {ρ ρ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {b : ℕ} {φ₁ φ₂ : K →+* K'} {B : Set K'}
    {V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} {ψ₁ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R}
    (hψ₁ : ∀ x : R, ((ψ₁ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hle1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R ≤ V) (hle2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R' ≤ V) {c1 : K'} {m1 : Fin r → ℤ} (hc1 : c1 ≠ 0)
    (hm1 : single m1 c1 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R) (hV1 : V = Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c1 m1}))
    (CV1 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre V (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ ρ) b = ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b).map ψ₁).map (Subalgebra.inclusion hle1))
    (hcent21 : ∀ x : R', x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R' ρ' b →
      (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hle2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange x.2)⟩ : V) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre V (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ ρ) b) (c : K) (n : Fin r → ℤ) :
    ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' ((fun x : R' => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R' ρ' b : Set R')), ∃ N : ℕ,
      z * single m1 c1 ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ c) n ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ b c n) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨N0, z₁, hz₁, e⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.gradedCenter_extension_clear_denominators hc1 hm1 hV1 hle1 CV1 _ (hcent21 x hx)
  refine ⟨N0, ?_⟩
  have h := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.map_mul_monomialInverse_mem c n φ₁ B ψ₁ hψ₁ z₁ hz₁
  rw [e] at h
  exact h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.mul_monomialInverse_mem_of_pow {Y U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {c1 cg : K} {m1 mg : Fin r → ℤ} (hc1 : c1 ≠ 0) {n : ℕ}
    (hw : z * single m1 c1 ^ n * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cg mg ∈ Y) (hih : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c1 m1 ∈ U) (hYU : Y ≤ U) :
    z * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cg mg ∈ U := by
  have u := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.monomialInverse_mul_single hc1 m1
  have hp : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c1 m1 * single m1 c1) ^ n = 1 := by rw [u, one_pow]
  have e : z * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cg mg = (z * single m1 c1 ^ n * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cg mg) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c1 m1 ^ n := by
    linear_combination (-(z * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cg mg)) * hp
  rw [e]
  exact U.mul_mem (hYU hw) (U.pow_mem hih n)

end

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}
variable {K' : Type u} [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.mem_integralClosure_of_mem_adjoin {S : Set (FractionRing A)} {x : FractionRing A} (hx : x ∈ Algebra.adjoin A S) : x ∈ _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra S :=
  show IsIntegral (Algebra.adjoin A S) x from
    (isIntegral_algebraMap (R := Algebra.adjoin A S) (x := (⟨x, hx⟩ : Algebra.adjoin A S)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.subset_normalizedBlowupField (X G : Set (FractionRing A)) (g : FractionRing A) : X ⊆ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g :=
  fun _ hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.mem_integralClosure_of_mem_adjoin (Algebra.subset_adjoin (Or.inl hx))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.quotient_mem_normalizedBlowupField (X G : Set (FractionRing A)) (g : FractionRing A) {y : FractionRing A} (hy : y ∈ G) :
    y * g⁻¹ ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g := by
  have : y * Ring.inverse g = y * g⁻¹ := by rw [Ring.inverse_eq_inv']
  rw [← this]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.mem_integralClosure_of_mem_adjoin (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.squareDescent_getD (τ : Fin r → FractionRing A) (L : List (FractionRing A × (Fin r → ℤ))) (l : ℕ)
    (hl : l < L.length) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ L).getD l 1 = (L.getD l (1, 0)).1 ^ 2 * ∏ D : Fin r, τ D ^ (-((L.getD l (1, 0)).2 D)) := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList
  rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getD_eq_getElem _ _ hl]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.squareDescent_getD_mem (τ : Fin r → FractionRing A) (L : List (FractionRing A × (Fin r → ℤ))) (l : ℕ)
    (hl : l < L.length) :
    (L.getD l (1, 0)).1 ^ 2 * ∏ D : Fin r, τ D ^ (-((L.getD l (1, 0)).2 D)) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ L :=
  List.mem_map_of_mem (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt L (1, 0) hl)

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.SquareDescent
