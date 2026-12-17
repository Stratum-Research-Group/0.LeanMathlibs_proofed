import Desingularization.SemistableReduction.SeriesFamilies.BoundaryIdealTube
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeTorusCompatible
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.one_mem_boundaryIdeal_top (hI : CoherentIdealProperties k) (hVar : NormalVarietyProperties k) (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) : (1 : B.K) ∈ B.F.π ⊤ := by
  have htopB : (⊤ : Subalgebra k B.K) ∈ B.F.X := hVar.top B.F.var
  have htopA : (⊤ : Subalgebra k A.K) ∈ A.F.X := hVar.top A.F.var
  obtain ⟨g, -, hg0, hg⟩ := exists_boundaryIdeal_eq_spanIn_singleton hI A.pp htopA
  rw [hc.π_eq _ htopB]
  have hgmem : i g ∈ {g' | ∃ R ∈ A.F.X, Desingularization.LogRegularModels.Dominates ⊤ (R.map i) ∧ ∃ f ∈ A.F.π R, g' = i f} := by
    refine ⟨⊤, htopA, ⟨le_top, ?_⟩, g, by rw [hg]; exact Submodule.subset_span rfl, rfl⟩
    rintro f ⟨hf, hfu⟩
    refine ⟨Algebra.mem_top, fun hu => hfu ⟨hf, hu.2.1, ?_⟩⟩
    obtain ⟨a, -, rfl⟩ := Subalgebra.mem_map.mp hf
    exact Subalgebra.mem_map.mpr ⟨a⁻¹, Algebra.mem_top, map_inv₀ i a⟩
  have hig : i g ≠ 0 := (map_ne_zero i).mpr hg0
  have h1 : (1 : B.K) = ((⟨(i g)⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k B.K)) • i g) := by
    rw [Subalgebra.smul_def]; exact (inv_mul_cancel₀ hig).symm
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hgmem)

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.mem_tube_of_ring_eq_top (hI : CoherentIdealProperties k) (hVar : NormalVarietyProperties k) (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {z : Subalgebra k B.K} (w : Desingularization.LogRegularModels.SeminormPoint k B.K) (hw : w.R = ⊤)
    (hcz : w.HasCenter z) : w ∈ B.F.tube {z} :=
  ⟨by rw [hw]; exact hVar.top B.F.var, by rw [hw]; exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.one_mem_boundaryIdeal_top hI hVar A B i v N hc,
    z, Set.mem_singleton z, hcz⟩

end
end Desingularization.SemistableReduction.BallFamilies.CubeTorusCompatible
