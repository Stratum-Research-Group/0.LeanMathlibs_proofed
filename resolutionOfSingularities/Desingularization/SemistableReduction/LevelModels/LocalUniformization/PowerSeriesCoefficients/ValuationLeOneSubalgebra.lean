import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpecPreimageMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsCubeGaussExtension
universe u

namespace ExistsCubeGaussExtension
variable {k L : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field L] [Algebra k L]

theorem isIntegral_mono {D E : Subalgebra vk.integer L} (h : D ≤ E) {x : L} (hx : IsIntegral D x) : IsIntegral E x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

theorem toFun_algebraMap_le_one (η : SeminormPoint vk L) (c : vk.integer) : η.v (algebraMap vk.integer L c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply vk.integer k L]
  rcases η.triv with h | h
  · rw [h]
    exact_mod_cast c.2
  · by_cases h0 : algebraMap vk.integer k c = 0
    · rw [h0, map_zero, toFun_zero]
      exact zero_le_one
    · exact (h _ h0).le

def valuationLeOneSubalgebra (η : SeminormPoint vk L) : Subalgebra vk.integer L where
  carrier := {x | x ∈ η.R ∧ η.v x ≤ 1}
  mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
    rw [η.mul x hx.1 y hy.1]; exact mul_le_one₀ hx.2 (η.nonneg y) hy.2⟩
  add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, (η.add x hx.1 y hy.1).trans (max_le hx.2 hy.2)⟩
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ c, toFun_algebraMap_le_one η c⟩
end ExistsCubeGaussExtension

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
