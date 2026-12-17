import Desingularization.SemistableReduction.InitialFrames.AutomorphismsAlongIsometry
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.IsometricConjugation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {A B : Type u} [NormedField A] [Algebra k A] [NormedField B] [IsUltrametricDist B] [Algebra k B]

noncomputable def mapAlongIsometry {ι : K →ₐ[k] A} {M B₀ : IntermediateField k K} {m : ℕ}
    (H : PolydiscHull ι M B₀ m) (f : A →ₐ[k] B) (hf : ∀ x, ‖f x‖ = ‖x‖) (η : K →ₐ[k] B)
    (hη : ∀ h, f (ι h) = η h) : PolydiscHull η M B₀ m where
  ex := (mapAlgHom (σ := Fin m) f).comp H.ex
  restr h ε hε := by
    simpa [Desingularization.NonarchimedeanAnalysis.IsRestricted, mapAlgHom_apply, coeff_map, hf] using H.restr h ε hε
  const h := by
    show constantCoeff (map (f : A →+* B) (H.ex h)) = η h
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, H.const]
    exact hη h
  cls h hne I hI := by
    show ‖coeff I (map (f : A →+* B) (H.ex h))‖ < ‖η h‖
    rw [coeff_map, ← hη, hf]
    simpa [hf] using H.cls h hne I hI
  base h hB := by
    show map (f : A →+* B) (H.ex h) = C (η h)
    rw [H.base h hB, map_C, ← hη]; rfl
  coord l := by
    have key : ∀ x ∈ Submodule.span A (Set.range H.ex),
        map (f : A →+* B) x ∈ Submodule.span B (Set.range ((mapAlgHom (σ := Fin m) f).comp H.ex)) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h, rfl⟩ := hx
        exact Submodule.subset_span ⟨h, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
      | smul a x _ ih =>
        rw [show map (f : A →+* B) (a • x) = f a • map (f : A →+* B) x by
          ext n; simp [coeff_map]]
        exact Submodule.smul_mem _ _ ih
    have := key _ (H.coord l)
    rwa [map_X] at this
  trans E' z hz := by
    obtain ⟨g, hG, h1, h2⟩ := H.trans (extensionOfIsometry E'.big (E'.i.comp f) (fun x => by simp [E'.iso, hf])) z hz
    have hmap : ∀ F : MvPowerSeries (Fin m) A, map ((extensionOfIsometry E'.big (E'.i.comp f) (fun x => by simp [E'.iso, hf])).i : A →+* E'.Q) F =
        map (E'.i : B →+* E'.Q) (map (f : A →+* B) F) := fun F => by
      ext n; simp only [coeff_map]; rfl
    refine ⟨g, hG, fun h => ?_, fun r c hs => ?_⟩
    · have := h1 h
      rw [hmap] at this
      rw [← hη]
      exact this
    · have := h2 r c hs
      simp only [hmap] at this
      exact this
  inv E' g hg r c hs := by
    have hmap : ∀ F : MvPowerSeries (Fin m) A, map ((extensionOfIsometry E'.big (E'.i.comp f) (fun x => by simp [E'.iso, hf])).i : A →+* E'.Q) F =
        map (E'.i : B →+* E'.Q) (map (f : A →+* B) F) := fun F => by
      ext n; simp only [coeff_map]; rfl
    have hg' : IsIsometryFixing (Set.range fun h : M =>
        (extensionOfIsometry E'.big (E'.i.comp f) (fun x => by simp [E'.iso, hf])).i (ι h)) g := by
      refine ⟨hg.1, fun x hx => hg.2 x ?_⟩
      obtain ⟨h, rfl⟩ := hx
      exact ⟨h, by show E'.i (η h) = E'.i (f (ι h)); rw [hη]⟩
    have := H.inv (extensionOfIsometry E'.big (E'.i.comp f) (fun x => by simp [E'.iso, hf])) g hg' r c hs
    simp only [hmap] at this
    exact this

lemma mapAlongIsometry_expansion {ι : K →ₐ[k] A} {M B₀ : IntermediateField k K} {m : ℕ}
    (H : PolydiscHull ι M B₀ m) (f : A →ₐ[k] B) (hf : ∀ x, ‖f x‖ = ‖x‖) (η : K →ₐ[k] B)
    (hη : ∀ h, f (ι h) = η h) (h : M) : (mapAlongIsometry H f hf η hη).ex h = map (f : A →+* B) (H.ex h) := rfl

end

end Desingularization.SemistableReduction.AffinoidFrames.IsometricConjugation
