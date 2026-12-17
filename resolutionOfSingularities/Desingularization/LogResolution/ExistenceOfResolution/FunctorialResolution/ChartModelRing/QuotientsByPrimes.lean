import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.ZeroFrames
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltsOnStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NonUnitInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientsByPrimes
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) : Type u := χ.S ⧸ Ideal.span {χ.C.equation p}

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByPrime {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) : Type u := χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.localizedIntegersResidue_surjective : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.residueHom.{u} p) := by
  intro x
  refine ⟨algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ⟨(x.down.val : ℤ)⟩, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.residueHom, IsLocalization.lift_eq]
  apply ULift.ext
  change (((x.down.val : ℤ)) : ZMod p) = x.down
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.natCast_eq_zero_primeField : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) = 0 := by
  apply ULift.ext
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.natCast_mem_span_divisorMonomial {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) :
    ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientByDefiningElement χ) ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} := by
  refine Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk _ χ.C.g, ?_⟩
  rw [← map_mul, ← map_natCast (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})), Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton.2 ⟨-1, by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation]; ring⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.QuotientsByPrimes
