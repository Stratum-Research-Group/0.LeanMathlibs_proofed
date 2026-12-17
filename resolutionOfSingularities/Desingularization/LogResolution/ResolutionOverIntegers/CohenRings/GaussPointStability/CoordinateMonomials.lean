import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartSectionHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.AmbientToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PolynomialGaussNormSup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RestrictSupportTail
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormalForm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart (zpow_mem_of_isUnitIn)
open NNReal
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

noncomputable def toExtensionRingHom {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) : c.A →+* K' :=
  (algebraMap K K').comp (c.A.val : c.A →ₐ[k] K).toRingHom

theorem chartElement_eq_ringHom_apply {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) (a : c.A) :
    chartElement (K' := K') c a = toExtensionRingHom (K' := K') c a := rfl

theorem coordinateMonomial_mem_of_isUnitIn {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) {R : Subalgebra k K'}
    (hx : ∀ i ∈ c.C.xs, IsUnitIn R (algebraMap K K' ((c.xA i : c.A) : K))) {e : Fin c.n → ℤ}
    (he : ∀ i, i ∉ c.C.xs → e i = 0) : coordinateMonomial (K' := K') c e ∈ R := by
  unfold coordinateMonomial
  refine Subalgebra.prod_mem _ fun i _ => ?_
  by_cases hi : i ∈ c.C.xs
  · exact zpow_mem_of_isUnitIn (hx i hi) _
  · rw [he i hi, zpow_zero]; exact R.one_mem

theorem coordinateMonomial_mul {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U)
    (hx : ∀ i ∈ c.C.xs, algebraMap K K' ((c.xA i : c.A) : K) ≠ 0) {e b : Fin c.n → ℤ}
    (he : ∀ i, i ∉ c.C.xs → e i = 0) (hb : ∀ i, i ∉ c.C.xs → b i = 0) :
    coordinateMonomial (K' := K') c e * coordinateMonomial (K' := K') c b = coordinateMonomial (K' := K') c (e + b) := by
  unfold coordinateMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ c.C.xs
  · rw [Pi.add_apply, zpow_add₀ (hx i hi)]
  · rw [Pi.add_apply, he i hi, hb i hi, add_zero, zpow_zero, one_mul]

theorem coordinateMonomial_natCast_eq_chartElement_prod {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) (a : Fin c.n → ℕ) :
    coordinateMonomial (K' := K') c (fun i => (a i : ℤ)) = chartElement (K' := K') c (∏ i, c.xA i ^ a i) := by
  rw [chartElement_eq_ringHom_apply, map_prod]
  unfold coordinateMonomial
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_natCast, map_pow]
  rfl
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem valuation_chartElement_eq_untiltNorm (hN : UntiltNormIsValuation V) {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {P : UntiltPoint V k K' t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hl : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) (a : c.A) (s : c.S)
    (hs : Ideal.Quotient.mk _ s = c.fch.ι a) :
    chartElement (K' := K') c a ∈ P.R ∧ P.seminorm (chartElement (K' := K') c a) = untiltNorm V P.ξ (j s) := by
  obtain ⟨h, hη⟩ := hl.2.2 a s hs
  have h' : chartElement (K' := K') c a ∈ P.R := h
  refine ⟨h', ?_⟩
  unfold UntiltPoint.seminorm
  rw [dif_pos h']
  have e : P.η ⟨chartElement (K' := K') c a, h'⟩ = P.η ⟨_, h⟩ := rfl
  rw [e, ← hη, UntiltFieldNorm.untiltFieldNorm_algebraMap V P.ξ hN P.dist, UntiltFieldNorm.untiltRingNorm_mk V P.ξ hN P.dist]

theorem valuation_mul_of_mem (hN : UntiltNormIsValuation V) (P : UntiltPoint V k K' t) {f g : K'} (hf : f ∈ P.R) (hg : g ∈ P.R) :
    P.seminorm (f * g) = P.seminorm f * P.seminorm g := by
  unfold UntiltPoint.seminorm
  rw [dif_pos (P.R.mul_mem hf hg), dif_pos hf, dif_pos hg]
  have e : P.η ⟨f * g, P.R.mul_mem hf hg⟩ = P.η ⟨f, hf⟩ * P.η ⟨g, hg⟩ := by
    rw [← map_mul]; rfl
  rw [e, UntiltFieldNorm.untiltFieldNorm_mul V P.ξ hN P.dist, NNReal.coe_mul]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
