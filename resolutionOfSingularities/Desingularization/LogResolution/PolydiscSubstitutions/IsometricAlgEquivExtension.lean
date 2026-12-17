import Desingularization.LogResolution.PolydiscSubstitutions.MapAlgHomSpan
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K Q Q' : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] [NormedField Q'] [IsUltrametricDist Q'] [Algebra k Q']

abbrev extensionOfIsometricAlgEquiv (e : Q ≃ₐ[k] Q') (he : ∀ x, ‖e x‖ = ‖x‖) (E : BigIsometricExtension k Q') : BigIsometricExtension k Q where
  Q := E.Q
  big := E.big
  i := E.i.comp e.toAlgHom
  iso x := by simp [E.iso, he]

lemma extensionOfIsometricAlgEquiv_embedding (e : Q ≃ₐ[k] Q') (he : ∀ x, ‖e x‖ = ‖x‖) (E : BigIsometricExtension k Q') (x : Q) :
    (extensionOfIsometricAlgEquiv e he E).i x = E.i (e x) := rfl

lemma map_extensionOfIsometricAlgEquiv_embedding {σ : Type} (e : Q ≃ₐ[k] Q') (he : ∀ x, ‖e x‖ = ‖x‖) (E : BigIsometricExtension k Q') (f : MvPowerSeries σ Q) :
    map ((extensionOfIsometricAlgEquiv e he E).i : Q →+* E.Q) f = map (E.i : Q' →+* E.Q) (map (e : Q →+* Q') f) := by
  ext I; simp [coeff_map, extensionOfIsometricAlgEquiv_embedding]

lemma map_mem_span_range_map {σ : Type} (e : Q ≃ₐ[k] Q') {ι : Type*} (g : ι → MvPowerSeries σ Q) {x : MvPowerSeries σ Q}
    (hx : x ∈ Submodule.span Q (Set.range g)) :
    map (e : Q →+* Q') x ∈ Submodule.span Q' (Set.range fun i => map (e : Q →+* Q') (g i)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have hsm : map (e : Q →+* Q') (c • a) = e c • map (e : Q →+* Q') a := by
      ext I; simp [coeff_map]
    rw [hsm]; exact Submodule.smul_mem _ _ ha

noncomputable def hullOfIsometricAlgEquiv {η : K →ₐ[k] Q} {η' : K →ₐ[k] Q'} {M B₀ B₀' : IntermediateField k K} {m : ℕ}
    (H : PolydiscHull η M B₀ m) (e : Q ≃ₐ[k] Q') (he : ∀ x, ‖e x‖ = ‖x‖) (hη : ∀ h, e (η h) = η' h)
    (hB : B₀' = B₀) : PolydiscHull η' M B₀' m where
  ex := (mapAlgHom e.toAlgHom).comp H.ex
  restr h := by
    intro ε hε
    simpa [coeff_map, he] using H.restr h ε hε
  const h := by
    simp [← hη, ← H.const h]
  cls h hh I hI := by
    simpa [coeff_map, he, ← hη] using H.cls h hh I hI
  base h hh := by
    rw [hB] at hh
    simp [H.base h hh, hη]
  coord l := by
    have := map_mem_span_range_map e H.ex (H.coord l)
    rw [map_X] at this
    exact this
  trans E z hz := by
    obtain ⟨g, hg, h1, h2⟩ := H.trans (extensionOfIsometricAlgEquiv e he E) z hz
    refine ⟨g, hg, fun h => ?_, fun r c h => ?_⟩
    · have := h1 h
      rw [extensionOfIsometricAlgEquiv_embedding, hη, map_extensionOfIsometricAlgEquiv_embedding] at this
      simpa using this
    · exact h2 r c h
  inv E g hg r c h := by
    have hg' : IsIsometryFixing (Set.range fun h : M => (extensionOfIsometricAlgEquiv e he E).i (η h)) g := by
      refine ⟨hg.1, ?_⟩
      rintro _ ⟨h, rfl⟩
      exact hg.2 _ ⟨h, by simp [hη]⟩
    exact H.inv (extensionOfIsometricAlgEquiv e he E) g hg' r c h

lemma hullOfIsometricAlgEquiv_expansion {η : K →ₐ[k] Q} {η' : K →ₐ[k] Q'} {M B₀ B₀' : IntermediateField k K} {m : ℕ}
    (H : PolydiscHull η M B₀ m) (e : Q ≃ₐ[k] Q') (he : ∀ x, ‖e x‖ = ‖x‖) (hη : ∀ h, e (η h) = η' h)
    (hB : B₀' = B₀) (h : M) : (hullOfIsometricAlgEquiv H e he hη hB).ex h = map (e : Q →+* Q') (H.ex h) := rfl

end

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
