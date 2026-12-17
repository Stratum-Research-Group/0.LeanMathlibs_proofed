import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.VerticalLocalToric
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.PullbackMonomials
import Desingularization.SemistableReduction.LevelModels.RationalCones.LatticeForms
open scoped BigOperators
namespace Desingularization.SemistableReduction.CellComplexes.StrataCells
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
universe u

namespace OrderFunction
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
variable (hL : PullbackMonomialsLocallyToric vk) {π : IdealSheaf vk K} {ξ : Subalgebra vk.integer K} (hP : IsPoint ξ) (hC : IsBoundaryComponent π ξ)
include hL hP hC

theorem ord_mul_of_isUnitIn {u : K} (hu : IsUnitIn ξ u) (x : K) : ord π ξ (u * x) = ord π ξ x :=
  (hL.ordF K π ξ hP hC).2 u hu x

theorem ord_div {m m' : K} (hm : m ∈ monomials π ξ) (hm' : m' ∈ monomials π ξ) :
    ord π ξ (m / m') = ord π ξ m - ord π ξ m' :=
  ((hL.ordF K π ξ hP hC).1 m hm m' hm').2.1

theorem ord_mul {m m' : K} (hm : m ∈ monomials π ξ) (hm' : m' ∈ monomials π ξ) :
    ord π ξ (m * m') = ord π ξ m + ord π ξ m' :=
  ((hL.ordF K π ξ hP hC).1 m hm m' hm').1

theorem ord_one (h1 : (1 : K) ∈ monomials π ξ) : ord π ξ 1 = 0 :=
  ((hL.ordF K π ξ hP hC).1 1 h1 1 h1).2.2.2.2 ⟨ξ.one_mem, one_ne_zero, by simpa using ξ.one_mem⟩

theorem ord_nonneg {m : K} (hm : m ∈ monomials π ξ) : 0 ≤ ord π ξ m :=
  ((hL.ordF K π ξ hP hC).1 m hm m hm).2.2.1

theorem ord_eq_of_isUnitIn_div {a b : K} (hb : b ≠ 0) (h : IsUnitIn ξ (a / b)) : ord π ξ a = ord π ξ b := by
  have := ord_mul_of_isUnitIn hL hP hC h b
  rwa [div_mul_cancel₀ a hb] at this
end OrderFunction

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem tropicalization_mem_monomialLattice {V : ModelSpace vk K} {π : IdealSheaf vk K} {η : Subalgebra vk.integer K} {m : K} (hm : m ∈ monomials π η) :
    tropicalization V π η m ∈ monomialLattice V π η :=
  AddSubgroup.subset_closure ⟨m, hm, rfl⟩

end

end Desingularization.SemistableReduction.CellComplexes.StrataCells
