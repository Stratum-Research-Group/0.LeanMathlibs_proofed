import Foliation.Curves.Local.Uniformization.LocalUniformizationInputs
import Foliation.Curves.Local.Derivations.HenselisationNormalFormStatements
import Foliation.Curves.Local.Derivations.CoordinateFields

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

noncomputable def chartPolyRing (c : TowerChart F T) : Subalgebra k Ω :=
  Algebra.adjoin k (Set.range F.residueCoord ∪ Set.range c.monomial ∪ Set.range c.normalizedCoord)

noncomputable def chartLocalRing [IsUltrametricDist Ω] (c : TowerChart F T) : Subalgebra k Ω := localizationAtContraction (chartPolyRing c)

noncomputable def chartFunctionField (c : TowerChart F T) : IntermediateField k Ω :=
  IntermediateField.adjoin k (Set.range F.residueCoord ∪ Set.range c.monomial ∪ Set.range c.normalizedCoord)

noncomputable def chartResiduePolyRing (c : TowerChart F T) : Subalgebra k Ω :=
  Algebra.adjoin k ((c.residueField : Set Ω) ∪ Set.range c.monomial ∪ Set.range c.normalizedCoord)

theorem range_u_eq (c : TowerChart F T) :
    Set.range c.normalizedCoord = {v | ∃ p : T.Index, p.1.val < T.numBlocks ∧ c.normalizedCoord p = v} := by
  ext v
  exact ⟨fun ⟨p, hp⟩ => ⟨p, p.1.2, hp⟩, fun ⟨p, _, hp⟩ => ⟨p, hp⟩⟩

theorem chartFunctionField_eq_coordField (c : TowerChart F T) : chartFunctionField c = c.coordField T.numBlocks := by
  rw [chartFunctionField, TowerChart.coordField, range_u_eq]

end Foliation.Curves.Local.Uniformization
