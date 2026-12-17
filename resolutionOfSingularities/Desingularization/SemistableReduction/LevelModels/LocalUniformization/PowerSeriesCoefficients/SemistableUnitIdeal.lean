import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdmissibleIdealRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem one_mem_radical {R : Subalgebra vk.integer K} {I : Set K} (h : (1 : K) ∈ I) : (1 : K) ∈ radical R I :=
  ⟨R.one_mem, 1, by rw [one_pow]; exact Submodule.subset_span h⟩

theorem isSemistable_of_one_mem {R : Subalgebra vk.integer K} {I : Set K} (C : LogCoordinates R I) (h1 : (1 : K) ∈ I) :
    C.IsSemistable := by
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := C.bdry
  refine Or.inl ?_
  by_contra hm
  have s : Fin C.m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hq : ((ϖ, 0) : k × (Fin C.r → ℤ)) ∈ polytopeMonoid vk C.t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hϖ1.le
  have hq' : ((ϖ⁻¹, -0) : k × (Fin C.r → ℤ)) ∉ polytopeMonoid vk C.t := by
    intro h
    have h2 : vk (ϖ⁻¹ * ((∏ i, C.t s i ^ (-(0 : Fin C.r → ℤ)) i : kˣ) : k)) ≤ 1 := h s
    have e : ((∏ i, C.t s i ^ (-(0 : Fin C.r → ℤ)) i : kˣ) : k) = 1 := by simp
    rw [e, mul_one, map_inv₀] at h2
    have h0 : vk ϖ ≠ 0 := (Valuation.ne_zero_iff vk).2 hϖ0
    exact absurd hϖ1 (not_lt.2 ((inv_le_one₀ (pos_iff_ne_zero.2 h0)).1 h2))
  have hN : algebraMap k K ϖ ∈ nonunitsIn R := by
    rw [C.maxl]
    exact Submodule.subset_span (Or.inl ⟨(ϖ, 0), hq, hϖ0, hq', (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const C.e ϖ).symm⟩)
  have h1' : (1 : K) ∈ radical R {algebraMap k K ϖ} := hrad ▸ one_mem_radical h1
  exact hN.2 (isUnitIn_of_one_mem_radical hN.1 h1')

theorem isOpenSubspace_of_subset {U V W : ModelSpace vk K} (h : IsOpenSubspace U W) (hUV : U ⊆ V) : IsOpenSubspace U V :=
  ⟨hUV, h.2⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
