import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreimageInvariantOpen
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem dominates_trans {R'' R' R : Subalgebra vk.integer K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem apply_mem_nonunitsIn_of_dominates_map (i : K →ₐ[k] K') {y : Subalgebra vk.integer K} {z : Subalgebra vk.integer K'} (hd : Dominates z (y.map (i.restrictScalars vk.integer)))
    {f : K} (hf : f ∈ nonunitsIn y) : i f ∈ nonunitsIn z := by
  apply hd.2
  refine ⟨⟨f, hf.1, rfl⟩, ?_⟩
  rintro ⟨-, hne, hinv⟩
  apply hf.2
  obtain ⟨g, hg, hgi⟩ := hinv
  have hf0 : f ≠ 0 := by
    intro h0
    apply hne
    simp [h0]
  refine ⟨hf.1, hf0, ?_⟩
  have : g = f⁻¹ := by
    apply i.toRingHom.injective
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]
    exact hgi
  exact this ▸ hg

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {z : Subalgebra vk.integer K'} (hz : IsLocalSubalgebra z) : IsLocalSubalgebra (z.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  have hx' : i x ∈ z := hx
  rcases hz (i x) hx' with h | h
  · left
    refine ⟨hx, fun h0 => h.2.1 (by simp [h0]), ?_⟩
    show i x⁻¹ ∈ z
    rw [map_inv₀]
    exact h.2.2
  · right
    refine ⟨(z.comap (i.restrictScalars vk.integer)).sub_mem (z.comap (i.restrictScalars vk.integer)).one_mem hx, fun h0 => h.2.1 (by rw [← map_one i, ← map_sub, h0, map_zero]), ?_⟩
    show i (1 - x)⁻¹ ∈ z
    rw [map_inv₀, map_sub, map_one]
    exact h.2.2

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {y : Subalgebra vk.integer K} {z : Subalgebra vk.integer K'} (hd : Dominates z (y.map (i.restrictScalars vk.integer))) :
    Dominates (z.comap (i.restrictScalars vk.integer)) y := by
  refine ⟨fun x hx => hd.1 ⟨x, hx, rfl⟩, fun f hf => ?_⟩
  have h := apply_mem_nonunitsIn_of_dominates_map i hd hf
  refine ⟨h.1, ?_⟩
  rintro ⟨-, hne, hinv⟩
  apply h.2
  refine ⟨h.1, fun h0 => hne (i.toRingHom.injective (by simpa using h0)), ?_⟩
  have : i f⁻¹ ∈ z := hinv
  rwa [map_inv₀] at this

theorem apply_mem_of_dominates_map (i : K →ₐ[k] K') {y : Subalgebra vk.integer K} {z : Subalgebra vk.integer K'} (hd : Dominates z (y.map (i.restrictScalars vk.integer)))
    {x : K} (hx : x ∈ y) : i x ∈ z :=
  hd.1 ⟨x, hx, rfl⟩

theorem span_image_span (i : K →ₐ[k] K') {y : Subalgebra vk.integer K} {z : Subalgebra vk.integer K'} (hle : ∀ x ∈ y, i x ∈ z)
    (S : Set K) : span z (i '' span y S) = span z (i '' S) := by
  apply Set.Subset.antisymm
  · unfold span
    refine SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span y S at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | smul a x _ hx =>
      have hax : i (a • x) = (⟨i a, hle a a.2⟩ : z) • i x := by
        rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
      rw [hax]
      exact Submodule.smul_mem _ _ hx
  · unfold span
    refine SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Submodule.subset_span hx, rfl⟩

theorem isHomogeneousSubalgebra_bot {j : ℕ} (G : TorusGrading vk K' j) : G.IsHomogeneousSubalgebra ⊥ := by
  intro x hx
  have hx' : x ∈ (⊥ : Subalgebra vk.integer K') := hx
  rw [Algebra.mem_bot] at hx'
  obtain ⟨c, rfl⟩ := hx'
  have h1 : algebraMap k K' c ∈ (G.pc 0).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule (⊥ : Subalgebra vk.integer K') := by
    refine ⟨?_, Subalgebra.algebraMap_mem _ c⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c G.one
  exact Submodule.mem_iSup_of_mem (0 : Fin j → ℤ) h1

theorem adjoin_bot_union (S : Set K') :
    Algebra.adjoin vk.integer (((⊥ : Subalgebra vk.integer K') : Set K') ∪ S) = Algebra.adjoin vk.integer S := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · intro x hx
      exact (bot_le : (⊥ : Subalgebra vk.integer K') ≤ Algebra.adjoin vk.integer S) hx
    · exact Algebra.subset_adjoin
  · exact Algebra.adjoin_mono Set.subset_union_right

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreimageInvariantOpen
