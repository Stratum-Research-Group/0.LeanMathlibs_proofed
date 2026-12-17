import Foliation.Compat.Algebra.MonomialAlgebra
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMonomialAlgebra
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Algebra
open Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra LogCharts
section ps
variable {r c d : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Rg : Type*} [CommRing Rg]
variable (k : Type*) [Field k] [Algebra k Rg]
lemma comp_lift_monomialHom {Rg' : Type*} [CommRing Rg'] [Algebra k Rg'] (f : Rg →ₐ[k] Rg')
    (mq : Multiplicative ↥Q →* Rg) (z : Fin c ⊕ Fin d → Rg) (mq' : Multiplicative ↥Q →* Rg')
    (z' : Fin c ⊕ Fin d → Rg') (hm : ∀ q, f (mq q) = mq' q) (hz : ∀ i, f (z i) = z' i) :
    f.comp (AddMonoidAlgebra.lift k Rg (TaylorMaps.MonomialExponents Q c d) (TaylorMaps.monomialHom mq z)) =
      AddMonoidAlgebra.lift k Rg' (TaylorMaps.MonomialExponents Q c d) (TaylorMaps.monomialHom mq' z') := by
  refine AddMonoidAlgebra.algHom_ext (fun t => ?_) (Subsingleton.elim _ _)
  simp only [AlgHom.comp_apply, AddMonoidAlgebra.lift_single, one_smul]
  show f (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorMaps.monomialHom mq z (Multiplicative.ofAdd t)) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorMaps.monomialHom mq' z' (Multiplicative.ofAdd t)
  rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorMaps.monomialHom_apply, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorMaps.monomialHom_apply, map_mul, hm, Finsupp.prod, Finsupp.prod, map_prod]
  simp only [map_pow, hz]
end ps
end Foliation.Compat.Algebra
