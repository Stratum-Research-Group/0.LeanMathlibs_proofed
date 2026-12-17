import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
noncomputable section
open scoped NNReal BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]

def trivialTorusGrading : TorusGrading vk K 0 where
  pc := fun _ => ⊤
  one := trivial
  mul := fun _ _ _ _ _ _ => trivial
  inv := fun _ _ _ => trivial
  indep := fun i => Disjoint.mono_right (iSup₂_le (fun j hj => absurd (Subsingleton.elim j i) hj)) disjoint_bot_right
  frac := fun x => ⟨x, Submodule.mem_iSup_of_mem 0 trivial, 1, Submodule.mem_iSup_of_mem 0 trivial, one_ne_zero, by simp⟩

theorem trivialTorusGrading_isHomogeneousSubalgebra (A : Subalgebra vk.integer K) : (trivialTorusGrading : TorusGrading vk K 0).IsHomogeneousSubalgebra A :=
  le_iSup_of_le 0 (le_inf (fun _ _ => trivial) le_rfl)

theorem trivialTorusGrading_isHomogeneousIdeal_span (V : ModelSpace vk K) (ϖ : K) (hϖ : ∀ A : Subalgebra vk.integer K, ϖ ∈ A) :
    (trivialTorusGrading : TorusGrading vk K 0).IsHomogeneousIdeal V (fun R => span R {ϖ}) :=
  fun A _ _ _ => ⟨{ϖ}, by simpa using hϖ A, fun _ _ => ⟨0, trivial⟩, fun _ _ => rfl⟩

variable [DiscretelyValuedBaseSubfield vk]

def trivialLocalPresentation (hL : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) : LocalPresentation vk K where
  N := 0
  τ := (Algebra.ofId K (MvPowerSeries (Fin 0) K)).restrictScalars k
  id0 := fun f => by simp [Algebra.ofId_apply, MvPowerSeries.algebraMap_apply]
  T := 1
  ε := fun _ => true
  expansion_radius := by simp
  lev := by
    obtain ⟨K₀, h⟩ := hL
    refine ⟨K₀, h, fun f hf d => ?_⟩
    classical
    simp only [AlgHom.restrictScalars_apply, Algebra.ofId_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, MvPowerSeries.coeff_C]
    split_ifs
    · exact hf
    · exact K₀.zero_mem

end Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField
