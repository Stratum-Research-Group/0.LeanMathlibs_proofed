import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap

open NNReal Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def valLtOneIdeal (V : PerfectCompleteValuation p O) : Ideal O where
  carrier := {x | V.v x < 1}
  add_mem' {a b} ha hb := lt_of_le_of_lt (V.v.map_add a b) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show V.v (c * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.le_one c)) hx

theorem mem_valLtOneIdeal_iff (V : PerfectCompleteValuation p O) (x : O) : x ∈ valLtOneIdeal V ↔ V.v x < 1 := Iff.rfl

instance instIsPrimeValLtOneIdeal (V : PerfectCompleteValuation p O) : (valLtOneIdeal V).IsPrime where
  ne_top' := by
    intro h
    have : (1 : O) ∈ valLtOneIdeal V := h ▸ Submodule.mem_top
    rw [mem_valLtOneIdeal_iff, map_one] at this
    exact lt_irrefl _ this
  mem_or_mem' {a b} h := by
    rw [mem_valLtOneIdeal_iff, map_mul] at h
    by_contra hc
    rw [not_or] at hc
    rw [mem_valLtOneIdeal_iff, mem_valLtOneIdeal_iff, not_lt, not_lt] at hc
    have ha : V.v a = 1 := le_antisymm (V.le_one a) hc.1
    have hb : V.v b = 1 := le_antisymm (V.le_one b) hc.2
    rw [ha, hb, one_mul] at h
    exact lt_irrefl _ h

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap
