import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.SpanInUnitMultiple
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.PrimeElementIn
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations end Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialExponents

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity IsLocalRing

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialExponents.le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialExponents.coe_prod_pow {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (γ : Fin c.n → ℕ) :
    (((∏ i, c.xA i ^ γ i : c.A)) : K) = ∏ i, ((c.xA i : c.A) : K) ^ γ i := by
  push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialExponents.exists_mul_eq_exponent_of_eq_spanIn_pow (hED : DvdExponentsOfPowEqUnitMulMonomial.{u}) {p : ℕ} [Fact p.Prime] {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U)
    (R : Subalgebra k K) (hRc : R ∈ spec c.A) [IsLocalRing R]
    (h : ∀ l ∈ c.C.xs, ((c.xA l : c.A) : K) ∈ R)
    (hm : ∀ l : c.C.xs, (⟨_, h l l.2⟩ : R) ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) (fun l : c.C.xs => (maximalIdeal R).toCotangent ⟨_, hm l⟩))
    (m : K) (hm0 : m ≠ 0) (hmR : m ∈ R) (r₀ : ℕ) (hr : 0 < r₀) (hpi : π R = spanIn R {m ^ r₀}) :
    ∃ γ : Fin c.n → ℕ, ∀ i, r₀ * γ i = c.C.α i := by
  have hAR := le_of_mem_spec hRc
  obtain ⟨u, hu, e⟩ := GeneratorsUpToUnit.exists_isUnitIn_eq_mul_of_spanIn_eq R (pow_ne_zero r₀ hm0) (hpi.symm.trans (c.pi R hRc))
  have hnu : ∀ i ∈ c.C.xs, ¬ IsUnitIn R ((c.xA i : c.A) : K) := by
    intro i hi hU
    have hmi := hm ⟨i, hi⟩
    rw [mem_maximalIdeal, mem_nonunits_iff] at hmi
    exact hmi (isUnit_iff_exists_inv.2 ⟨(⟨_, hU.2.2⟩ : R), Subtype.ext (mul_inv_cancel₀ hU.2.1)⟩)
  refine hED k K R (fun i => ((c.xA i : c.A) : K)) c.C.xs c.C.α m u r₀ hr
    (fun i => hAR (c.xA i).2) (fun i hi => ?_) hnu (fun i hi l hl hli' => ?_) c.C.α_zero hmR hu
    (by rw [e, coe_prod_pow])
  · rcases Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.logCoordIsUnitOrPrime k K p π U c R hRc i
      (Nat.one_le_iff_ne_zero.1 (c.C.α_pos i hi)) with h' | h'
    · exact absurd h' (hnu i hi)
    · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.isPrimeElementIn_imp_isPrimeElementIn h'
  · rintro ⟨b, hb, hlb⟩
    exact GeneratorsUpToUnit.ne_mul_of_linearIndependent_toCotangent (A := R) (fun l : c.C.xs => ⟨⟨_, h l l.2⟩, hm l⟩) hli
      (i := ⟨i, hi⟩) (l := ⟨l, hl⟩) (fun h' => hli' (congrArg Subtype.val h')) ⟨b, hb⟩ (Subtype.ext hlb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.MonomialExponents
