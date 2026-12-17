import Desingularization.LogResolution.TorusFamilies.CharacterArithmetic
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.Torification.TorificationPreservesGood
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinCharacters (i : K →ₐ[k] K') (A₀ : Subalgebra k K) {Λ : Type} (χ : Λ → K') (Q : Set Λ) : Subalgebra k K' :=
  Algebra.adjoin k (i '' (A₀ : Set K) ∪ χ '' Q)

theorem map_mem_adjoinCharacters (i : K →ₐ[k] K') {A₀ : Subalgebra k K} {Λ : Type} (χ : Λ → K') (Q : Set Λ) {a : K}
    (ha : a ∈ A₀) : i a ∈ adjoinCharacters i A₀ χ Q := Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)

theorem character_mem_adjoinCharacters (i : K →ₐ[k] K') (A₀ : Subalgebra k K) {Λ : Type} (χ : Λ → K') {Q : Set Λ} {x : Λ}
    (hx : x ∈ Q) : χ x ∈ adjoinCharacters i A₀ χ Q := Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)

theorem adjoinCharacters_fg (i : K →ₐ[k] K') {A₀ : Subalgebra k K} {Λ : Type} [AddCommGroup Λ] {χ : Λ → K'} {Q : Set Λ} {a₀ : Λ}
    (h0 : χ 0 = 1) (hm : ∀ x y, χ (x + y) = χ x * χ y) (hA : A₀.FG) (hS : IsSplitWithOrderUnit Q a₀) : (adjoinCharacters i A₀ χ Q).FG := by
  obtain ⟨G₀, hG₀⟩ := hA
  obtain ⟨G, hGf, hGQ, hQG⟩ := exists_finite_generating_of_isSplitWithOrderUnit hS
  rw [Subalgebra.fg_def]
  refine ⟨i '' (G₀ : Set K) ∪ χ '' G, ((G₀.finite_toSet.image _).union (hGf.image _)), le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_mono
    apply Set.union_subset_union
    · exact Set.image_mono (fun x hx => hG₀ ▸ Algebra.subset_adjoin hx)
    · exact Set.image_mono hGQ
  · apply Algebra.adjoin_le
    rintro _ (⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩)
    · rw [← hG₀] at ha
      have : i a ∈ (Algebra.adjoin k (G₀ : Set K)).map i := ⟨a, ha, rfl⟩
      rw [AlgHom.map_adjoin] at this
      exact Algebra.adjoin_mono Set.subset_union_left this
    · exact character_mem_of_mem_closure h0 hm (fun t ht => Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)) (hQG hx)

theorem generatesField_of_adjoin_eq_top (i : K →ₐ[k] K') (μ : K') (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    (B : Subalgebra k K') (A₀ : Subalgebra k K) (hA₀ : GeneratesField A₀) (hAB : ∀ a ∈ A₀, i a ∈ B) {t : K'} (ht : t ∈ B)
    {h : K} (hμ : t = i h * μ) (ht0 : t ≠ 0) : GeneratesField B := by
  have hle : IntermediateField.adjoin k (Set.range i ∪ {μ}) ≤ IntermediateField.adjoin k (B : Set K') := by
    rw [IntermediateField.adjoin_le_iff]
    have hiF : ∀ y, i y ∈ IntermediateField.adjoin k (B : Set K') := by
      intro y
      obtain ⟨a, ha, b, hb, -, rfl⟩ := hA₀ y
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (hAB a ha)) (IntermediateField.subset_adjoin _ _ (hAB b hb))
    rintro _ (⟨y, rfl⟩ | hy)
    · exact hiF y
    · rw [Set.mem_singleton_iff.1 hy]
      have hh : i h ≠ 0 := by rintro e; rw [e, zero_mul] at hμ; exact ht0 hμ
      have : μ = t / i h := by rw [hμ]; field_simp
      rw [this]; exact div_mem (IntermediateField.subset_adjoin _ _ ht) (hiF h)
  intro x
  have hx : x ∈ IntermediateField.adjoin k (B : Set K') := hle (htop ▸ IntermediateField.mem_top)
  rw [IntermediateField.mem_adjoin_iff_div] at hx
  obtain ⟨r, hr, s, hs, rfl⟩ := hx
  rw [Algebra.adjoin_eq] at hr hs
  by_cases h0 : s = 0
  · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [h0]⟩
  · exact ⟨r, hr, s, hs, h0, rfl⟩

theorem isPowerInvariant_adjoin (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (S : Set K') (hS : ∀ f ∈ S, IsPowerHomogeneous i μ f) :
    IsPowerInvariant i μ (Algebra.adjoin k S) := by
  intro f hf
  set H := {g | g ∈ Algebra.adjoin k S ∧ IsPowerHomogeneous i μ g}
  have hHH : H * H ⊆ H := by
    rintro _ ⟨a, ⟨ha, l, g, rfl⟩, b, ⟨hb, l', g', rfl⟩, rfl⟩
    refine ⟨Subalgebra.mul_mem _ ha hb, l + l', g * g', ?_⟩
    rw [map_mul, zpow_add₀ hμ]; ring
  induction hf using Algebra.adjoin_induction with
  | mem y hy => exact Submodule.subset_span ⟨Algebra.subset_adjoin hy, hS y hy⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Subalgebra.one_mem _, 0, 1, by simp⟩)
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | mul y z _ _ hy hz =>
    exact Submodule.span_mono hHH (Submodule.span_mul_span k H H ▸ Submodule.mul_mem_mul hy hz)

end
end Desingularization.LogResolution.Torification.TorificationPreservesGood
