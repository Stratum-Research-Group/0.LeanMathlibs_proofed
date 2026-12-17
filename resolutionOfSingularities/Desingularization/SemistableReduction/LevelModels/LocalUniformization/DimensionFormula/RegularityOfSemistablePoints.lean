import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialsOverResidueConstants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra IsLocalRing MvPolynomial
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isNoetherianRing_of_forall_algebraMap_mem (R : Subalgebra vk.integer K) [IsLocalRing R] [Algebra.EssFiniteType vk.integer R]
    (hk : ∀ c : k, algebraMap k K c ∈ R) : IsNoetherianRing R := by
  letI : Algebra k R := (constantsHom R hk).toAlgebra
  haveI : IsScalarTower vk.integer k R := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  haveI : Algebra.EssFiniteType k R := Algebra.EssFiniteType.of_comp vk.integer k R
  exact Algebra.EssFiniteType.isNoetherianRing k R

theorem numVertices_eq_zero (R : Subalgebra vk.integer K) {πR : Set K} (C : LogCoordinates R πR)
    (hk : ∀ c : k, algebraMap k K c ∈ R) : C.m = 0 := by
  by_contra hm
  have s : Fin C.m := ⟨0, Nat.pos_of_ne_zero hm⟩
  set ϖ := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk
  have h0 : ϖ ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne
  have hlt : vk ϖ < 1 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt
  have hmem : ((ϖ, 0) : k × (Fin C.r → ℤ)) ∈ polytopeMonoid vk C.t := fun s => by
    show vk (ϖ * ((∏ i, C.t s i ^ (0 : Fin C.r → ℤ) i : kˣ) : k)) ≤ 1
    simpa using hlt.le
  have hnot : ((ϖ⁻¹, -0) : k × (Fin C.r → ℤ)) ∉ polytopeMonoid vk C.t := fun h => by
    have h2 : vk (ϖ⁻¹ * ((∏ i, C.t s i ^ (-(0 : Fin C.r → ℤ)) i : kˣ) : k)) ≤ 1 := h s
    have e : ((∏ i, C.t s i ^ (-(0 : Fin C.r → ℤ)) i : kˣ) : k) = 1 := by simp
    rw [e, mul_one, map_inv₀] at h2
    exact absurd h2 (not_le.2 ((one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff vk).2 h0))).2 hlt))
  have hN : monomialTerm C.e ((ϖ, 0) : k × (Fin C.r → ℤ)) ∈ nonunitsIn R := by
    rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨_, hmem, h0, hnot, rfl⟩)
  have e : monomialTerm C.e ((ϖ, 0) : k × (Fin C.r → ℤ)) = algebraMap k K ϖ := by simp [monomialTerm]
  rw [e] at hN
  exact hN.2 ⟨hk _, (map_ne_zero _).2 h0, by rw [← map_inv₀]; exact hk _⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts
