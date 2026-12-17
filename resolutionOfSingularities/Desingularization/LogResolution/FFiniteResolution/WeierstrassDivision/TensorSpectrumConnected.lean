import Desingularization.LogResolution.UniformizationStates.ClopenDiagonalNeighborhood
import Desingularization.LogResolution.UniformizationStates.SeparableDiagonalLocus
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.PBasisDegree.TensorSpectrumConnected
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem norm_lmul_mem_tensorSpectrum {C N : Type u} [NormedField C] [NormedField N] [IsUltrametricDist N] [NormedAlgebra C N] :
    (fun z => ‖Algebra.TensorProduct.lmul' C z‖) ∈ tensorSpectrum C N N := by
  refine ⟨fun a b => by simp, fun a b => ?_, fun a b => by simp⟩
  simp only [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem mem_range_algebraMap_of_isSeparable {C N : Type u} [Field C] [Field N] [Algebra C N] [IsAlgClosed C] {a : N}
    (ha : IsSeparable C a) : a ∈ Set.range (algebraMap C N) :=
  minpoly.mem_range_of_degree_eq_one C a
    (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible ha.isIntegral))

theorem isConnected_tensorSpectrum_of_clopenNbhdDiagonalFinite {p : ℕ} (hCF : LinearCompactness.ClopenNbhdDiagonalFinite.{u} p) (C N : Type u) [NormedField C]
    [IsUltrametricDist C] [CompleteSpace C] [NormedField N] [IsUltrametricDist N] [CompleteSpace N]
    [NormedAlgebra C N] [CharP C p] [IsAlgClosed C] (honto : ∀ r : ℝ, 0 ≤ r → ∃ c : C, ‖c‖ = r) :
    IsConnected (tensorSpectrum C N N) := by
  set x0 : N ⊗[C] N → ℝ := fun z => ‖Algebra.TensorProduct.lmul' C z‖ with hx0def
  have hx0 : x0 ∈ tensorSpectrum C N N := norm_lmul_mem_tensorSpectrum
  have key : ∀ s : Set (tensorSpectrum C N N), IsClopen s → (⟨x0, hx0⟩ : tensorSpectrum C N N) ∈ s → s = Set.univ := by
    intro s hs hmem
    have hpre : ((↑) ⁻¹' (Subtype.val '' s) : Set (tensorSpectrum C N N)) = s :=
      Subtype.val_injective.preimage_image s
    obtain ⟨t, ht, hall⟩ := hCF C N (Subtype.val '' s) honto (by rw [hpre]; exact hs) ⟨_, hmem, rfl⟩
    refine Set.eq_univ_of_forall fun y => ?_
    have hy : y.1 ∈ Subtype.val '' s := hall y.1 y.2 fun a ha => by
      obtain ⟨c, rfl⟩ := mem_range_algebraMap_of_isSeparable (ht a ha)
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, sub_self]
      exact TensorSpectrumClopen.apply_zero_of_mem_tensorSpectrum y.2
    obtain ⟨y', hy', hyy⟩ := hy
    rwa [← Subtype.ext hyy]
  rw [isConnected_iff_connectedSpace, connectedSpace_iff_clopen]
  refine ⟨⟨⟨x0, hx0⟩⟩, fun s hs => ?_⟩
  by_cases h : (⟨x0, hx0⟩ : tensorSpectrum C N N) ∈ s
  · exact Or.inr (key s hs h)
  · left
    have := key sᶜ hs.compl h
    simpa using this

end Desingularization.LogResolution.PBasisDegree.TensorSpectrumConnected
