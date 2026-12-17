import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CombinationSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.SquareDirections
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceGeneratorBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceSquares
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.CenterExtension
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.HomogeneousCenters
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.TransportedCoefficients
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.ColumnInvariantDirection
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}
variable {K' : Type u} [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.columnInvariant_direction {N N' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r} {b : ℕ}
    (hI : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant N.chart N.exceptionalGenerators N.residual N.piCoefficient N.piExponent N.coordinateScales b) (hI' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant N'.chart N'.exceptionalGenerators N'.residual N'.piCoefficient N'.piExponent N'.coordinateScales b)
    (hC' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (N'.baseSubalgebra : Set (FractionRing A)))
    (φ₁ φ₂ : FractionRing A →+* K') (B : Set K') (V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) (S : Subalgebra k K')
    (hS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart V : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) = (fun x => single 0 x) '' (S : Set K'))
    {c2 : K'} {m2 : Fin r → ℤ} (hc2 : c2 ≠ 0) (hm2 : single m2 c2 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)
    (hV2 : V = Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c2 m2}))
    (hle1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart ≤ V) (hle2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart ≤ V)
    (ψ₂ : N'.chart →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)
    (hψ₂ : ∀ x : N'.chart, ((ψ₂ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (hcent : ∀ x : N.chart, x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre N.chart N.residual b →
      (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r), hle1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange x.2)⟩ : V) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre V (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ N'.residual) b)
    (hCV2 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre V (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ N'.residual) b = ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre N'.chart N'.residual b).map ψ₂).map (Subalgebra.inclusion hle2))
    {L L' : List (FractionRing A × (Fin r → ℤ))} (hL : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N.chart N.residual b N.coordinateScales L)
    (hL' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N'.chart N'.residual b N'.coordinateScales L') :
    ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L, φ₁ g ∈ Submodule.span S (φ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L'}) := by
  intro g hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
  have hp1 := hL.2.1 p hp
  have h1 := hcent ⟨_, hp1.2.choose⟩ hp1.2.choose_spec
  obtain ⟨N0, z, hz, hzv⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.gradedCenter_extension_clear_denominators hc2 hm2 hV2 hle2 hCV2 _ h1
  have hyv : (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = single (p.2 + N0 • m2) (φ₁ p.1 * c2 ^ N0) := by
    rw [hzv]
    show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ (single p.2 p.1) * _ = _
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single]; simp only [single_pow, single_mul_single]
  have h6 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.mem_span_transportedGenerators φ₂ B N'.chart _ ψ₂ hψ₂ z hz
  have hZ0S : ∀ β ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B, β.coeff 0 ∈ S := by
    intro β hβ
    refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.mem_of_single_mem hS ?_
    have e := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous β 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_degree_zero B _ hβ)
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component at e
    rw [← e]
    exact hle2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_le φ₂ B N'.chart hβ)
  have hR' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra N'.chart := hI'.2.2.1.1
  have h7 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.coeff_mem_of_transportedGenerators φ₂ B N'.chart _ hR' (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.isHomogeneous_gradedCenter _ _ _) S hZ0S (p.2 + N0 • m2) _ h6
  rw [hyv] at h7
  simp only [coeff_single, Finsupp.single_eq_same] at h7
  have hCS : ∀ c ∈ N'.baseSubalgebra, φ₂ c ∈ S := by
    intro c hc
    refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.mem_of_single_mem hS (hle2 ?_)
    have hc0 : (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
      rw [hC']; exact ⟨c, hc, rfl⟩
    have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (φ := φ₂) (B := B) hc0.1
    rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single] at this
  have h8 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.squares_mem_of_columnList hL' hC' S φ₂ hCS (p.2 + N0 • m2) _ h7
  set τ₂ : Fin r → K' := fun D => φ₂ (N'.coordinateScales D) with hτ₂
  set τ₁ : Fin r → K' := fun D => φ₁ (N.coordinateScales D) with hτ₁
  have hZ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c2 m2 ^ (2 * N0) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ₂ (-(p.2 + N0 • m2)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ₁ p.2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
      single 0 (c2⁻¹ ^ (2 * N0) * (∏ D : Fin r, τ₂ D ^ (-((-(p.2 + N0 • m2)) D))) *
        ∏ D : Fin r, τ₁ D ^ (-(p.2 D))) := by
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist, single_pow, single_mul_single]
    congr 1
    ext D
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hZU : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c2 m2 ^ (2 * N0) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ₂ (-(p.2 + N0 • m2)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ₁ p.2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ V := by
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ _) ?_) ?_
    · rw [hV2]; exact Algebra.subset_adjoin (Or.inr rfl)
    · refine hle2 ?_
      rw [hτ₂, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coefficientMap_tauTwist]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.tauMonomial_mem_of_columnInvariant hI' _)
    · refine hle1 ?_
      rw [hτ₁, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coefficientMap_tauTwist]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.tauMonomial_mem_of_columnInvariant hI _)
  rw [hZ] at hZU
  have hz := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.mem_of_single_mem hS hZU
  have hd : ∀ D, τ₂ D ≠ 0 ∨ (p.2 + N0 • m2) D = 0 := fun D =>
    Or.inl ((map_ne_zero φ₂).2 (hI'.2.2.2.2.2.2.2.2.1 D).1)
  have key : φ₁ p.1 ^ 2 * ∏ D : Fin r, τ₁ D ^ (-(p.2 D)) =
      ((φ₁ p.1 * c2 ^ N0) ^ 2 * ∏ D : Fin r, τ₂ D ^ (-((p.2 + N0 • m2) D))) *
        (c2⁻¹ ^ (2 * N0) * (∏ D : Fin r, τ₂ D ^ (-((-(p.2 + N0 • m2)) D))) * ∏ D : Fin r, τ₁ D ^ (-(p.2 D))) := by
    have e1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.prod_zpow_neg_mul hd
    have e2 : c2 ^ N0 * c2⁻¹ ^ N0 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hc2, one_pow]
    linear_combination (-(φ₁ p.1 ^ 2 * (∏ D : Fin r, τ₁ D ^ (-(p.2 D))) * (c2 ^ N0 * c2⁻¹ ^ N0 + 1))) * e2 +
      (-(φ₁ p.1 ^ 2 * (∏ D : Fin r, τ₁ D ^ (-(p.2 D))) * (c2 ^ N0 * c2⁻¹ ^ N0) ^ 2)) * e1
  have hgoal : φ₁ (p.1 ^ 2 * ∏ D : Fin r, N.coordinateScales D ^ (-(p.2 D))) = φ₁ p.1 ^ 2 * ∏ D : Fin r, τ₁ D ^ (-(p.2 D)) := by
    simp [hτ₁, map_prod, map_zpow₀]
  show φ₁ (p.1 ^ 2 * ∏ D : Fin r, N.coordinateScales D ^ (-(p.2 D))) ∈ _
  rw [hgoal, key, mul_comm]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coe_mul_mem_submodule (⟨_, hz⟩ : S) h8

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.ColumnInvariantDirection
