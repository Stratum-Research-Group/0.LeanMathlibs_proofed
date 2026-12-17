import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TensorMapLeft
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]

theorem isConnected_of_isCompact_of_isPreconnected_inter_preimage {f : α → β} (hf : Continuous f) {X : Set α} {Y : Set β}
    (hX : IsCompact X) (hXY : f '' X = Y) (hY : IsConnected Y)
    (hfib : ∀ y ∈ Y, IsPreconnected (X ∩ f ⁻¹' {y})) : IsConnected X := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy⟩ := hY.nonempty
    rw [← hXY] at hy
    obtain ⟨x, hx, -⟩ := hy
    exact ⟨x, hx⟩
  intro u v hu hv hXuv ⟨a, haX, hau⟩ ⟨b, hbX, hbv⟩
  by_contra hne
  have hdis : ∀ x ∈ X, x ∈ u → x ∈ v → False := fun x hx h1 h2 => hne ⟨x, hx, h1, h2⟩
  set A := f '' (X ∩ vᶜ)
  set B := f '' (X ∩ uᶜ)
  have hA : IsClosed A := ((hX.inter_right hv.isClosed_compl).image hf).isClosed
  have hB : IsClosed B := ((hX.inter_right hu.isClosed_compl).image hf).isClosed
  have hcov : Y ⊆ A ∪ B := by
    rw [← hXY]
    rintro _ ⟨x, hx, rfl⟩
    rcases hXuv hx with h | h
    · exact Or.inl ⟨x, ⟨hx, fun h' => hdis x hx h h'⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, fun h' => hdis x hx h' h⟩, rfl⟩
  have hYA : (Y ∩ A).Nonempty :=
    ⟨f a, hXY ▸ ⟨a, haX, rfl⟩, a, ⟨haX, fun h => hdis a haX hau h⟩, rfl⟩
  have hYB : (Y ∩ B).Nonempty :=
    ⟨f b, hXY ▸ ⟨b, hbX, rfl⟩, b, ⟨hbX, fun h => hdis b hbX h hbv⟩, rfl⟩
  obtain ⟨y, hyY, ⟨a', ⟨ha'X, ha'v⟩, ha'y⟩, ⟨b', ⟨hb'X, hb'u⟩, hb'y⟩⟩ :=
    isPreconnected_closed_iff.1 hY.isPreconnected A B hA hB hcov hYA hYB
  have hF := hfib y hyY
  have hsub : X ∩ f ⁻¹' {y} ⊆ u ∪ v := fun x hx => hXuv hx.1
  have hdisj : X ∩ f ⁻¹' {y} ∩ (u ∩ v) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx h1 h2
    exact hdis x hx.1 h1 h2
  have ha'u : a' ∈ u := (hXuv ha'X).resolve_right ha'v
  have hb'v : b' ∈ v := (hXuv hb'X).resolve_left hb'u
  have := hF u v hu hv hsub ⟨a', ⟨ha'X, ha'y⟩, ha'u⟩ ⟨b', ⟨hb'X, hb'y⟩, hb'v⟩
  rw [hdisj] at this
  exact Set.not_nonempty_empty this

end

section
variable {𝕜 R : Type u} [NormedField 𝕜] [CommRing R] [Algebra 𝕜 R] {x : R → ℝ} (hx : IsMultiplicativeSeminorm x)

theorem algebraMap_fractionRing_quotient (c : 𝕜) :
    algebraMap 𝕜 (FractionRing (R ⧸ kerIdeal x hx)) c = toFractionRingQuotient hx (algebraMap 𝕜 R c) := by
  rw [IsScalarTower.algebraMap_apply 𝕜 (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx))]
  rfl

@[instance_reducible] noncomputable def normedAlgebraFractionRingQuotient (h𝕜 : ∀ c, x (algebraMap 𝕜 R c) = ‖c‖) :
    NormedAlgebra 𝕜 (FractionRing (R ⧸ kerIdeal x hx)) where
  norm_smul_le c q := by
    rw [Algebra.smul_def, norm_mul, algebraMap_fractionRing_quotient, norm_toFractionRingQuotient, h𝕜]

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
