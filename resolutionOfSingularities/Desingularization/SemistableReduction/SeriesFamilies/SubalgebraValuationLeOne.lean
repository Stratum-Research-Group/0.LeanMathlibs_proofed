import Desingularization.SemistableReduction.SeriesFamilies.AlgHomMemSpec
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.CubeGaussExtension
universe u

namespace CubeGaussExtension
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem isIntegral_of_le {D E : Subalgebra k L} (h : D ≤ E) {x : L} (hx : IsIntegral D x) : IsIntegral E x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

def subalgebraValuationLeOne (η : Desingularization.LogRegularModels.SeminormPoint k L) : Subalgebra k L where
  carrier := {x | x ∈ η.R ∧ η.v x ≤ 1}
  mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
    rw [η.mul x hx.1 y hy.1]; exact mul_le_one₀ hx.2 (η.nonneg y) hy.2⟩
  add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, (η.add x hx.1 y hy.1).trans (max_le hx.2 hy.2)⟩
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ c, η.triv c⟩
end CubeGaussExtension

end Desingularization.SemistableReduction.BallFamilies
