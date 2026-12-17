import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentationExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusCompat
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

lemma one_mem_boundaryIdeal_top_of_isCube (hI : IdealSheafProperties vk) (hVar : VarietyProperties vk) (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N) : (1 : B.K) ∈ B.F.π ⊤ := by
  have htopB : (⊤ : Subalgebra vk.integer B.K) ∈ B.F.X := hVar.top B.F.var
  have htopA : (⊤ : Subalgebra vk.integer A.K) ∈ A.F.X := hVar.top A.F.var
  obtain ⟨g, -, hg0, hg⟩ := exists_boundaryIdeal_eq_span_singleton hI A.pp htopA
  rw [hc.π_eq _ htopB]
  have hgmem : i g ∈ {g' | ∃ R ∈ A.F.X, Dominates ⊤ (R.map (i.restrictScalars vk.integer)) ∧ ∃ f ∈ A.F.π R, g' = i f} := by
    refine ⟨⊤, htopA, ⟨le_top, ?_⟩, g, by rw [hg]; exact Submodule.subset_span rfl, rfl⟩
    rintro f ⟨hf, hfu⟩
    refine ⟨Algebra.mem_top, fun hu => hfu ⟨hf, hu.2.1, ?_⟩⟩
    obtain ⟨a, -, rfl⟩ := Subalgebra.mem_map.mp hf
    exact Subalgebra.mem_map.mpr ⟨a⁻¹, Algebra.mem_top, map_inv₀ i a⟩
  have hig : i g ≠ 0 := (map_ne_zero i).mpr hg0
  have h1 : (1 : B.K) = ((⟨(i g)⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra vk.integer B.K)) • i g) := by
    rw [Subalgebra.smul_def]; exact (inv_mul_cancel₀ hig).symm
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hgmem)

lemma mem_tube_of_isCube_of_support_eq_top (hI : IdealSheafProperties vk) (hVar : VarietyProperties vk) (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N) {z : Subalgebra vk.integer B.K} (w : SeminormPoint vk B.K) (hw : w.R = ⊤)
    (hcz : w.HasCenter z) : w ∈ B.F.tube {z} :=
  ⟨by rw [hw]; exact hVar.top B.F.var, by rw [hw]; exact one_mem_boundaryIdeal_top_of_isCube hI hVar A B i v N hc,
    z, Set.mem_singleton z, hcz⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusCompat
