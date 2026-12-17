import Desingularization.SemistableReduction.SeriesFamilies.CubeRestrictionDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubePreimageInvariantOpen
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem dominates_trans {R'' R' R : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R'' R') (h2 : Desingularization.LogRegularModels.Dominates R' R) :
    Desingularization.LogRegularModels.Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem apply_mem_nonUnits_of_dominates (i : K →ₐ[k] K') {y : Subalgebra k K} {z : Subalgebra k K'} (hd : Desingularization.LogRegularModels.Dominates z (y.map i))
    {f : K} (hf : f ∈ Desingularization.LogRegularModels.nonUnits y) : i f ∈ Desingularization.LogRegularModels.nonUnits z := by
  apply hd.2
  refine ⟨⟨f, hf.1, rfl⟩, ?_⟩
  rintro ⟨-, hne, hinv⟩
  apply hf.2
  obtain ⟨g, hg, hgi⟩ := hinv
  have hf0 : f ≠ 0 := by
    intro h0; apply hne; simp [h0]
  refine ⟨hf.1, hf0, ?_⟩
  have : g = f⁻¹ := by
    apply i.toRingHom.injective
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]
    exact hgi
  exact this ▸ hg

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {z : Subalgebra k K'} (hz : IsLocalSubalgebra z) : IsLocalSubalgebra (z.comap i) := by
  intro x hx
  have hx' : i x ∈ z := hx
  rcases hz (i x) hx' with h | h
  · left
    refine ⟨hx, fun h0 => h.2.1 (by simp [h0]), ?_⟩
    show i x⁻¹ ∈ z
    rw [map_inv₀]; exact h.2.2
  · right
    refine ⟨(z.comap i).sub_mem (z.comap i).one_mem hx, fun h0 => h.2.1 (by rw [← map_one i, ← map_sub, h0, map_zero]), ?_⟩
    show i (1 - x)⁻¹ ∈ z
    rw [map_inv₀, map_sub, map_one]; exact h.2.2

theorem dominates_comap (i : K →ₐ[k] K') {y : Subalgebra k K} {z : Subalgebra k K'} (hd : Desingularization.LogRegularModels.Dominates z (y.map i)) :
    Desingularization.LogRegularModels.Dominates (z.comap i) y := by
  refine ⟨fun x hx => hd.1 ⟨x, hx, rfl⟩, fun f hf => ?_⟩
  have h := apply_mem_nonUnits_of_dominates i hd hf
  refine ⟨h.1, ?_⟩
  rintro ⟨-, hne, hinv⟩
  apply h.2
  refine ⟨h.1, fun h0 => hne (i.toRingHom.injective (by simpa using h0)), ?_⟩
  have : i f⁻¹ ∈ z := hinv
  rwa [map_inv₀] at this

theorem apply_mem_of_dominates (i : K →ₐ[k] K') {y : Subalgebra k K} {z : Subalgebra k K'} (hd : Desingularization.LogRegularModels.Dominates z (y.map i))
    {x : K} (hx : x ∈ y) : i x ∈ z :=
  hd.1 ⟨x, hx, rfl⟩

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {y : Subalgebra k K} {z : Subalgebra k K'} (hle : ∀ x ∈ y, i x ∈ z)
    (S : Set K) : Desingularization.LogRegularModels.spanIn z (i '' Desingularization.LogRegularModels.spanIn y S) = Desingularization.LogRegularModels.spanIn z (i '' S) := by
  apply Set.Subset.antisymm
  · unfold Desingularization.LogRegularModels.spanIn
    refine SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span y S at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul a x _ hx =>
      have hax : i (a • x) = (⟨i a, hle a a.2⟩ : z) • i x := by
        rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
      rw [hax]; exact Submodule.smul_mem _ _ hx
  · unfold Desingularization.LogRegularModels.spanIn
    refine SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Submodule.subset_span hx, rfl⟩

theorem invariant_bot {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K' j) : G.IsInvariant ⊥ := by
  intro x hx
  have hx' : x ∈ (⊥ : Subalgebra k K') := hx
  rw [Algebra.mem_bot] at hx'
  obtain ⟨c, rfl⟩ := hx'
  have h1 : algebraMap k K' c ∈ G.pc 0 ⊓ Subalgebra.toSubmodule (⊥ : Subalgebra k K') := by
    refine ⟨?_, Subalgebra.algebraMap_mem _ c⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c G.one
  exact Submodule.mem_iSup_of_mem (0 : Fin j → ℤ) h1

theorem adjoin_bot_union (S : Set K') :
    Algebra.adjoin k (((⊥ : Subalgebra k K') : Set K') ∪ S) = Algebra.adjoin k S := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · intro x hx; exact (bot_le : (⊥ : Subalgebra k K') ≤ Algebra.adjoin k S) hx
    · exact Algebra.subset_adjoin
  · exact Algebra.adjoin_mono Set.subset_union_right

end Desingularization.SemistableReduction.BallFamilies.CubePreimageInvariantOpen
