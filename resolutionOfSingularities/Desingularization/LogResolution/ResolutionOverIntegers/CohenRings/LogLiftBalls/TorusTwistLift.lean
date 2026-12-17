import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TorusCharacterTwist end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TorusCharacterTwist
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TorusCharacterTwist
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TorusCharacterTwist.character {J : ℕ} (c : Fin J → (WittVector p O)ˣ) (v : Fin J → ℤ) :
    (WittVector p O)ˣ := ∏ k, c k ^ v k

variable {S : Type w} [CommRing S] {J : ℕ} (𝒜 : (Fin J → ℤ) → AddSubgroup S) [GradedRing 𝒜]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TorusCharacterTwist.componentMap (c : Fin J → (WittVector p O)ˣ) (j : S →+* WittVector p O)
    (v : Fin J → ℤ) : 𝒜 v →+ WittVector p O :=
  (AddMonoidHom.mulLeft (character c v : WittVector p O)).comp
    ((j : S →+ WittVector p O).comp (𝒜 v).subtype)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TorusCharacterTwist.componentMap_apply (c : Fin J → (WittVector p O)ˣ) (j : S →+* WittVector p O)
    (v : Fin J → ℤ) (x : 𝒜 v) :
    componentMap 𝒜 c j v x = (character c v : WittVector p O) * j x := rfl

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TorusCharacterTwist.unitsSubOneValLtOne (V : PerfectCompleteValuation p O) : Subgroup (WittVector p O)ˣ where
  carrier := {a | V.v (WittVector.constantCoeff (a : WittVector p O) - 1) < 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul] at *
    have e : WittVector.constantCoeff (a : WittVector p O) *
          WittVector.constantCoeff (b : WittVector p O) - 1 =
        WittVector.constantCoeff (a : WittVector p O) *
            (WittVector.constantCoeff (b : WittVector p O) - 1) +
          (WittVector.constantCoeff (a : WittVector p O) - 1) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ha)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left bot_le (V.le_one _)) hb
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have h1 : WittVector.constantCoeff ((a⁻¹ : (WittVector p O)ˣ) : WittVector p O) *
        WittVector.constantCoeff (a : WittVector p O) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have e : WittVector.constantCoeff ((a⁻¹ : (WittVector p O)ˣ) : WittVector p O) - 1 =
        WittVector.constantCoeff ((a⁻¹ : (WittVector p O)ˣ) : WittVector p O) *
          (-(WittVector.constantCoeff (a : WittVector p O) - 1)) := by
      linear_combination h1
    rw [e, map_mul, Valuation.map_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left bot_le (V.le_one _)) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TorusCharacterTwist.character_mem_unitsSubOneValLtOne (V : PerfectCompleteValuation p O) (c : Fin J → (WittVector p O)ˣ) (hc : ∀ k, c k ∈ unitsSubOneValLtOne V)
    (v : Fin J → ℤ) : character c v ∈ unitsSubOneValLtOne V :=
  Subgroup.prod_mem _ fun k _ => Subgroup.zpow_mem _ (hc k) _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TorusCharacterTwist
