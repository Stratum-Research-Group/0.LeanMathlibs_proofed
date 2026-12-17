import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BaseRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallCenters
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_isLocalizationOf {A R' T : Subalgebra k K} (h : IsLocalizationOf A R') (hA : A ≤ T)
    (hinv : ∀ b ∈ A, IsUnitIn R' b → b⁻¹ ∈ T) : R' ≤ T := by
  intro x hx
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := h.2 x hx
  rw [div_eq_mul_inv]
  exact T.mul_mem (hA ha) (hinv b hb hu)

theorem not_toFun_lt_one_of_isUnitIn {w : LocalSeminorm k K} {R : Subalgebra k K} (hc : w.IsCentredAt R) {b : K} (hu : IsUnitIn R b) :
    ¬ w.v b < 1 := fun h => ((hc.2 b hu.1).2.1 h) hu
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem isUnitIn_of_isCenteredAt {w : LocalSeminorm k K} {R : Subalgebra k K} (hc : w.IsCentredAt R) {b : K} (hb : b ∈ R)
    (h : ¬ w.v b < 1) : IsUnitIn R b := by
  by_contra hn
  exact h ((hc.2 b hb).2.2 hn)

theorem untiltNorm_lt_one_iff {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (z : WittVector p O) :
    untiltNorm V ξ z < 1 ↔ V.v (z.coeff 0) < 1 := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have h := GaussNormTeichmullerMonomials.untiltNorm_eq_one_iff hN hξ z
  have h1 := (hN ξ hξ).2.2.2.2.2.1 z
  have h2 := V.le_one (z.coeff 0)
  constructor
  · intro hz; exact lt_of_le_of_ne h2 (fun he => (ne_of_lt hz) (h.2 he))
  · intro hz; exact lt_of_le_of_ne h1 (fun he => (ne_of_lt hz) (h.1 he))
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallCenters
