import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeTowerRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SeenMonomiallyUnitIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RestrictedExponent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundedNonarchAbsValue
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableOnCubePullback end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableOnCubePullback
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization 

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (BoundaryContainsParameters B.F tt)]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.faithfulSMul_field [FaithfulSMul k K] (j : ℕ) : FaithfulSMul k (T.Kf j) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K (T.Kf j)]
  exact (algebraMap K (T.Kf j)).injective.comp (FaithfulSMul.algebraMap_injective k K)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (BoundaryContainsParameters B.F tt)]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.isDominatedByMonomials_of_isSeenMonomiallyAt {K' : Type u} [Field K'] [Algebra k K'] {j : ℕ} {F : EquivariantBoundaryVariety k K' j} {I J : IdealSheaf k K'}
    {w : LocalSeminorm k K'} (h : IsSeenMonomiallyAt F I J w) : IsDominatedByMonomials F I J w := by
  obtain ⟨R, ⟨hR, hg⟩, hc, rest⟩ := h
  exact ⟨R, hR, hg, hc, rest⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (BoundaryContainsParameters B.F tt)]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.isSeenMonomiallyAt_of_isDominatedByMonomials {K' : Type u} [Field K'] [Algebra k K'] {j : ℕ} {F : EquivariantBoundaryVariety k K' j} {I J : IdealSheaf k K'}
    {w : LocalSeminorm k K'} (h : IsDominatedByMonomials F I J w) : IsSeenMonomiallyAt F I J w := by
  obtain ⟨R, hR, hg, hc, rest⟩ := h
  exact ⟨R, ⟨hR, hg⟩, hc, rest⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (BoundaryContainsParameters B.F tt)]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.exists_pos_exp_bounds (n₁ r₀ : ℕ) (h1 : 1 ≤ n₁) (h2 : 1 ≤ r₀) :
    ∃ ε r c : ℝ, 0 < ε ∧ 0 < r ∧ r < Real.exp (-(2 * ε)) ∧ 0 ≤ c ∧ c < r ^ n₁ ∧
      Real.exp (-1) < c ^ (2 * r₀) := by
  have hn : (1 : ℝ) ≤ n₁ := by exact_mod_cast h1
  have hr : (1 : ℝ) ≤ r₀ := by exact_mod_cast h2
  have hx : 0 < (n₁ : ℝ) * r₀ := by positivity
  refine ⟨1 / (16 * ((n₁ : ℝ) * r₀)), Real.exp (-(1 / (4 * ((n₁ : ℝ) * r₀)))), Real.exp (-(1 / (3 * (r₀ : ℝ)))),
    by positivity, Real.exp_pos _, ?_, (Real.exp_pos _).le, ?_, ?_⟩
  · apply Real.exp_lt_exp.2
    have e : 2 * (1 / (16 * ((n₁ : ℝ) * r₀))) = 1 / (8 * ((n₁ : ℝ) * r₀)) := by field_simp; ring
    rw [e]; apply neg_lt_neg
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · rw [← Real.exp_nat_mul]; apply Real.exp_lt_exp.2
    have e : (n₁ : ℝ) * -(1 / (4 * ((n₁ : ℝ) * r₀))) = -(1 / (4 * (r₀ : ℝ))) := by field_simp
    rw [e]; apply neg_lt_neg
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · rw [← Real.exp_nat_mul]; apply Real.exp_lt_exp.2
    have e : ((2 * r₀ : ℕ) : ℝ) * -(1 / (3 * (r₀ : ℝ))) = -(2 / 3) := by push_cast; field_simp
    rw [e]; norm_num

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (BoundaryContainsParameters B.F tt)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.isCenter_iff_isCenteredAt_of_liesOver {K' : Type u} [Field K'] [Algebra k K'] {P : UntiltPoint V k K' tt} {w : LocalSeminorm k K'} (h : P.LiesOver w)
    (R : Subalgebra k K') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ↔ w.IsCentredAt R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter LocalSeminorm.IsCentredAt
  rw [h.1]; simp only [h.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination.untiltIdealNorm_eq_idealNorm_of_liesOver {K' : Type u} [Field K'] [Algebra k K'] {P : UntiltPoint V k K' tt} {w : LocalSeminorm k K'} (h : P.LiesOver w)
    (W : PointSpace k K') (J : IdealSheaf k K') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P = idealNorm W J w := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm idealNorm
  congr 1
  ext t
  simp only [Set.mem_setOf_eq, isCenter_iff_isCenteredAt_of_liesOver V h, h.2]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.MonomialDomination
