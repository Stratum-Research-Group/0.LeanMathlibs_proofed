import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DoubleDescriptionSpan
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.DoubleDescription

theorem exists_finset_generators_of_inequalities (r : ℕ) : ∀ L : List (LinearFunctional r), ∃ G : Finset (RatVector r),
    (∀ g ∈ G, ∀ ψ ∈ L, 0 ≤ ψ g) ∧
    (∀ x, (∀ ψ ∈ L, 0 ≤ ψ x) → x ∈ Submodule.span NonnegRat (G : Set (RatVector r))) ∧
    (∀ w : LinearFunctional r, (∀ g ∈ G, 0 ≤ w g) → w ∈ Submodule.span NonnegRat {ψ | ψ ∈ L}) := by
  intro L
  induction L with
  | nil =>
    refine ⟨coordinateGenerators r, fun g _ ψ hψ => absurd hψ (List.not_mem_nil), fun x _ => mem_span_coordinateGenerators r x,
      fun w hw => ?_⟩
    rw [eq_zero_of_nonneg_coordinateGenerators r w hw]
    exact Submodule.zero_mem _
  | cons φ L ih =>
    obtain ⟨G, ha, hb, hc⟩ := ih
    refine ⟨doubleDescriptionStep φ G, nonneg_of_mem_doubleDescriptionStep φ L G ha, fun x hx => ?_, mem_span_cons_of_nonneg_doubleDescriptionStep φ L G hc⟩
    exact mem_span_doubleDescriptionStep φ G x (hb x fun ψ hψ => hx ψ (List.mem_cons_of_mem _ hψ))
      (hx φ (List.mem_cons_self ..))

end DoubleDescription

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.DoubleDescription in
theorem farkasLemma : FarkasLemma := by
  intro r m φ u hu
  obtain ⟨G, ha, -, hc⟩ := exists_finset_generators_of_inequalities r (List.ofFn φ)
  have hG : ∀ g ∈ G, 0 ≤ u g := fun g hg =>
    hu g fun i => ha g hg (φ i) ((List.mem_ofFn' φ _).mpr ⟨i, rfl⟩)
  have hmem := hc u hG
  have hset : {ψ | ψ ∈ List.ofFn φ} = Set.range φ := Set.ext fun ψ => List.mem_ofFn' φ ψ
  rw [hset, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hcu⟩ := hmem
  exact ⟨fun i => (c i : ℚ), fun i => (c i).2, by rw [← hcu]; rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
