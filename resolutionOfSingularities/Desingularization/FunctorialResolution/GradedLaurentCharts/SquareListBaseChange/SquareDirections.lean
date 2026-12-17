import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CombinationSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.OddGenerators
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.OddElementDescent
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildWeightDichotomy
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceGeneratorBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceLocalizationFiniteness
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceSquares
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealFlatBaseChange
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.SquareDirections
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.mem_of_single_mem {U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} {S : Subalgebra k K'}
    (hS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart U : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) = (fun x => single 0 x) '' (S : Set K')) {x : K'}
    (hx : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ U) : x ∈ S := by
  have h : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart U : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) := ⟨hx, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants x⟩
  rw [hS] at h
  obtain ⟨y, hy, hxy⟩ := h
  have := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r => f.coeff 0) hxy
  simp only [coeff_single, Finsupp.single_eq_same] at this
  rwa [← this]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coefficientMap_tauTwist (φ : K →+* K') (τ : Fin r → K) (w : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ w) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (fun D => φ (τ D)) w := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist, mapRingHom_single, map_prod, map_zpow₀]

end

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}
variable {K' : Type u} [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.node_direction_agrees {N N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {Dset : Finset (Fin r)} {D : Fin r}
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators) (hI' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N'.chart N'.generatorSets N'.piCoefficient N'.piExponent N'.weightTwoCoefficients Dset N'.divisorGenerators)
    (hC' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (N'.constants : Set (FractionRing A)))
    (φ₁ φ₂ : FractionRing A →+* K') (B : Set K') (U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) (S : Subalgebra k K')
    (hS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart U : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) = (fun x => single 0 x) '' (S : Set K'))
    {c1 c2 : K'} {m1 m2 : Fin r → ℤ} (hc1 : c1 ≠ 0) (hm1 : single m1 c1 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₁ B N.chart)
    (hU1 : U = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₁ B N.chart) c1 m1) (hc2 : c2 ≠ 0) (hm2 : single m2 c2 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₂ B N'.chart)
    (hU2 : U = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₂ B N'.chart) c2 m2)
    (ψ₁ : N.chart →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₁ B N.chart) (hψ₁ : ∀ x : N.chart, ((ψ₁ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₁ B N.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
        AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff))
    (ψ₂ : N'.chart →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₂ B N'.chart) (hψ₂ : ∀ x : N'.chart, ((ψ₂ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₂ B N'.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
        AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff))
    (hfl : ψ₂.Flat) {F F' : List (FractionRing A × (Fin r → ℤ))}
    (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) (hF' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N'.chart N'.weightTwoCoefficients D F') :
    ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F, φ₁ g ∈ Submodule.span S (φ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.weightTwoCoefficients F'}) := by
  intro g hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
  have hp1 := hF.2.1 p hp
  have hψ₁' : ∀ x : N.chart, ((ψ₁ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₁ B N.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :=
    fun x => (hψ₁ x).trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq φ₁ _)
  have hψ₂' : ∀ x : N'.chart, ((ψ₂ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₂ B N'.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :=
    fun x => (hψ₂ x).trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq φ₂ _)
  have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.map_mem_traceIdeal N.chart D φ₁ B hI.1 ψ₁ hψ₁' ⟨_, hp1.2.choose⟩ hp1.2.choose_spec
  have e1 : ((ψ₁ ⟨_, hp1.2.choose⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₁ B N.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = single p.2 (φ₁ p.1) := by
    rw [hψ₁']; simp [mapRingHom_single]
  have h2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.traceIdeal_ascends hc1 hm1 D _ h1
  have hUU : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₁ B N.chart) c1 m1 = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₂ B N'.chart) c2 m2 := hU1.symm.trans hU2
  have hxU : ((ψ₁ ⟨_, hp1.2.choose⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₁ B N.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₂ B N'.chart) c2 m2 :=
    hUU ▸ h2.choose
  have h3 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.mem_traceIdeal_congr hUU D h2.choose hxU h2.choose_spec
  have h4 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceIdeal_descends_of_fg hc2 hm2 D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.oddIdeal_baseChange_fg φ₂ B N'.chart D hI'.1 hI'.2.1 ψ₂ hψ₂') ⟨_, hxU⟩ h3
  refine h4.elim fun N0 hN0 => hN0.elim fun y hy => ?_
  have hyv : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = single (p.2 + N0 • m2) (φ₁ p.1 * c2 ^ N0) := by
    rw [← hy.2]; show _ * _ = _; rw [e1]; simp only [single_pow, single_mul_single]
  have h5 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal_flatBaseChange_eq_span k _ K' r N'.chart D φ₂ B hI'.1 hI'.2.1 ψ₂ hψ₂ hfl y).1 hy.1
  have h6 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.mem_span_traceGenerators φ₂ B N'.chart D y h5
  have hR2U : ∀ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₂ B N'.chart, x ∈ U := fun x hx => hU2 ▸ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hx
  have hR1U : ∀ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ₁ B N.chart, x ∈ U := fun x hx => hU1 ▸ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hx
  have hZ0S : ∀ β ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B, β.coeff 0 ∈ S := by
    intro β hβ
    refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.mem_of_single_mem hS ?_
    have e := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous β 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_degree_zero B _ hβ)
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component at e
    rw [← e]
    exact hR2U _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_le φ₂ B N'.chart hβ)
  have h7 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coeff_traceGenerators φ₂ B N'.chart D hI'.1 S hZ0S (p.2 + N0 • m2) _ h6
  rw [hyv] at h7
  simp only [coeff_single, Finsupp.single_eq_same] at h7
  have hCS : ∀ c ∈ N'.constants, φ₂ c ∈ S := by
    intro c hc
    refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.mem_of_single_mem hS (hR2U _ ?_)
    have hc0 : (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
      rw [hC']; exact ⟨c, hc, rfl⟩
    have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coefficientMap_mem_baseChange φ₂ B N'.chart hc0.1
    simpa [mapRingHom_single] using this
  have h8 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceCoefficients_square hF' hC' S φ₂ hCS (p.2 + N0 • m2) _ h7
  have hμ : ∀ D ∉ Dset, p.2 D = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.weight_eq_zero_of_single_mem hI hp1.1 hp1.2.choose
  have hm20 : ∀ D ∉ Dset, m2 D = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.weight_support_baseChange hI' φ₂ B hc2 hm2
  have hw0 : ∀ D ∉ Dset, (p.2 + N0 • m2) D = 0 := fun D hD => by simp [hμ D hD, hm20 D hD]
  have hnw0 : ∀ D ∉ Dset, (-(p.2 + N0 • m2)) D = 0 := fun D hD => by simp [hμ D hD, hm20 D hD]
  set τ₂ : Fin r → K' := fun D => φ₂ (N'.weightTwoCoefficients D) with hτ₂
  set τ₁ : Fin r → K' := fun D => φ₁ (N.weightTwoCoefficients D) with hτ₁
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
  have hZU : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c2 m2 ^ (2 * N0) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ₂ (-(p.2 + N0 • m2)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ₁ p.2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ U := by
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ _) ?_) ?_
    · rw [hU2]; exact Algebra.subset_adjoin (Or.inr rfl)
    · refine hR2U _ ?_
      rw [hτ₂, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coefficientMap_tauTwist]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coefficientMap_mem_baseChange φ₂ B N'.chart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mem hI' hnw0)
    · refine hR1U _ ?_
      rw [hτ₁, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coefficientMap_tauTwist]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coefficientMap_mem_baseChange φ₁ B N.chart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mem hI hμ)
  rw [hZ] at hZU
  have hz := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.mem_of_single_mem hS hZU
  have hd : ∀ D, τ₂ D ≠ 0 ∨ (p.2 + N0 • m2) D = 0 := fun D =>
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ne_zero_or_eq_zero hI' hw0 D).imp (fun h => (map_ne_zero φ₂).2 h) id
  have key : φ₁ p.1 ^ 2 * ∏ D : Fin r, τ₁ D ^ (-(p.2 D)) =
      ((φ₁ p.1 * c2 ^ N0) ^ 2 * ∏ D : Fin r, τ₂ D ^ (-((p.2 + N0 • m2) D))) *
        (c2⁻¹ ^ (2 * N0) * (∏ D : Fin r, τ₂ D ^ (-((-(p.2 + N0 • m2)) D))) * ∏ D : Fin r, τ₁ D ^ (-(p.2 D))) := by
    have e1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.prod_zpow_neg_mul hd
    have e2 : c2 ^ N0 * c2⁻¹ ^ N0 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hc2, one_pow]
    linear_combination (-(φ₁ p.1 ^ 2 * (∏ D : Fin r, τ₁ D ^ (-(p.2 D))) * (c2 ^ N0 * c2⁻¹ ^ N0 + 1))) * e2 +
      (-(φ₁ p.1 ^ 2 * (∏ D : Fin r, τ₁ D ^ (-(p.2 D))) * (c2 ^ N0 * c2⁻¹ ^ N0) ^ 2)) * e1
  have hgoal : φ₁ (p.1 ^ 2 * ∏ D : Fin r, N.weightTwoCoefficients D ^ (-(p.2 D))) = φ₁ p.1 ^ 2 * ∏ D : Fin r, τ₁ D ^ (-(p.2 D)) := by
    simp [hτ₁, map_prod, map_zpow₀]
  show φ₁ (p.1 ^ 2 * ∏ D : Fin r, N.weightTwoCoefficients D ^ (-(p.2 D))) ∈ _
  rw [hgoal, key, mul_comm]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coe_mul_mem_submodule (⟨_, hz⟩ : S) h8

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.SquareDirections
