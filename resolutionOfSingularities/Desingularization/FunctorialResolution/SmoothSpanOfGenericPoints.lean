import Desingularization.FunctorialResolution.SingularLocusUnderSmoothMaps
import Desingularization.FunctorialResolution.GenericPointsFlat
import Mathlib.AlgebraicGeometry.Fiber
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial Topology

universe u

namespace Desingularization.FunctorialResolution

noncomputable def smoothSpanVariety (h : Ingredients.ReducedOfSmoothOverReduced.{u}) {k : Type u} [Field k] {X₁ X₂ X₃ : Desingularization.Functorial.Variety k}
    (a : SmoothMorphism X₁ X₂) (b : SmoothMorphism X₃ X₂) : Desingularization.Functorial.Variety k where
  scheme := pullback a.f b.f
  structureMap := pullback.fst a.f b.f ≫ X₁.structureMap
  reduced := by
    have := a.smooth
    have := X₃.reduced
    exact h _ _ (pullback.snd a.f b.f)
  separated := by
    have := b.smooth
    have : IsSeparated b.f := by
      have : IsSeparated (b.f ≫ X₂.structureMap) := by rw [b.overK]; exact X₃.separated
      exact IsSeparated.of_comp b.f X₂.structureMap
    have := X₁.separated
    infer_instance
  locally_of_finite_type := by
    have := b.smooth
    have := X₁.locally_of_finite_type
    infer_instance
  quasi_compact := by
    have : QuasiCompact b.f := by
      have : QuasiCompact (b.f ≫ X₂.structureMap) := by rw [b.overK]; exact X₃.quasi_compact
      have := X₂.separated
      exact QuasiCompact.of_comp b.f X₂.structureMap
    have := X₁.quasi_compact
    infer_instance

private lemma exists_maximal_generization {T : Type*} [TopologicalSpace T] [QuasiSober T] [T0Space T]
    (x : T) : ∃ z : T, z ⤳ x ∧ ∀ w : T, w ⤳ z → w = z := by
  obtain ⟨C, hC, hxC⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible {x} isIrreducible_singleton
  have hCc : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
  have hz : IsGenericPoint hC.1.genericPoint C := by
    simpa [hCc.closure_eq] using hC.1.isGenericPoint_genericPoint_closure
  refine ⟨hC.1.genericPoint, hz.specializes (hxC rfl), fun w hw => ?_⟩
  have hsub : C ⊆ closure {w} := hz.def ▸ hw.closure_subset
  have hle := hC.2 isIrreducible_singleton.closure hsub
  have hwC : w ∈ C := hle (subset_closure rfl)
  exact (hw.antisymm (hz.specializes hwC)).eq

theorem exists_smooth_span_of_generic_points (h : Ingredients.ReducedOfSmoothOverReduced.{u}) : Ingredients.ExistsSmoothSpanOfGenericPoints.{u} := by
  intro k _ _ p _ _ j R X₁ X₂ X₃ a b ξ₁ ξ₃ h₁ h₃ hξ
  let Y := smoothSpanVariety h a b
  let c : SmoothMorphism Y X₁ := ⟨pullback.fst a.f b.f, by have := b.smooth; exact inferInstanceAs (Smooth (pullback.fst a.f b.f)), rfl⟩
  let d : SmoothMorphism Y X₃ := ⟨pullback.snd a.f b.f, by have := a.smooth; exact inferInstanceAs (Smooth (pullback.snd a.f b.f)), by
    show pullback.snd a.f b.f ≫ X₃.structureMap = pullback.fst a.f b.f ≫ X₁.structureMap
    rw [← b.overK, ← a.overK, pullback.condition_assoc]⟩
  have hc : R.singularImage Y = c.f ⁻¹' R.singularImage X₁ := singularLocus_eq_preimage_smooth R c
  have hd : R.singularImage Y = d.f ⁻¹' R.singularImage X₃ := singularLocus_eq_preimage_smooth R d
  obtain ⟨y₀, hy₀₁, hy₀₃⟩ := Scheme.Pullback.exists_preimage_pullback ξ₁ ξ₃ hξ
  have hy₀ : y₀ ∈ Set.range (c.f.fiberι ξ₁) := by
    rw [Scheme.Hom.range_fiberι]; exact hy₀₁
  obtain ⟨y₀', rfl⟩ := hy₀
  obtain ⟨z', hz'y, hz'max⟩ := exists_maximal_generization y₀'
  have hemb := (c.f.fiberι ξ₁).isEmbedding.isInducing
  set z := c.f.fiberι ξ₁ z'
  have hzy : z ⤳ c.f.fiberι ξ₁ y₀' := hemb.specializes_iff.mpr hz'y
  have hz₁ : c.f z = ξ₁ := by
    have : z ∈ c.f ⁻¹' {ξ₁} := by rw [← Scheme.Hom.range_fiberι]; exact ⟨z', rfl⟩
    exact this
  have hzS : z ∈ R.singularImage Y := by
    rw [hc, Set.mem_preimage, hz₁]; exact h₁.1
  have hz₃ : d.f z = ξ₃ := by
    have hmem : d.f z ∈ R.singularImage X₃ := by rw [hd] at hzS; exact hzS
    refine h₃.2 _ hmem ?_
    have := hzy.map d.f.continuous
    rwa [show d.f (c.f.fiberι ξ₁ y₀') = ξ₃ from hy₀₃] at this
  refine ⟨Y, c, d, z, ⟨hzS, fun w hw hwz => ?_⟩, hz₁, hz₃, pullback.condition⟩
  have hw₁ : c.f w = ξ₁ := by
    rw [hc] at hw
    refine h₁.2 _ hw ?_
    have := hwz.map c.f.continuous
    rwa [hz₁] at this
  have hwr : w ∈ Set.range (c.f.fiberι ξ₁) := by
    rw [Scheme.Hom.range_fiberι]; exact hw₁
  obtain ⟨w', rfl⟩ := hwr
  rw [hz'max w' (hemb.specializes_iff.mp hwz)]

end Desingularization.FunctorialResolution
