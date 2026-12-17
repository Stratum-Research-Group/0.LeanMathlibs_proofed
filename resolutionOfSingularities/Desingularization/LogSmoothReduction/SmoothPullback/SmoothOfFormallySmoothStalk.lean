import Mathlib

open AlgebraicGeometry CategoryTheory Limits

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.smooth_snd_of_stalk {X Y Z : Scheme.{u}} (f : X ⟶ Z) (j : Y ⟶ Z) [IsOpenImmersion j]
    [LocallyOfFinitePresentation f]
    (h : ∀ x : X, f x ∈ Set.range j → (f.stalkMap x).hom.FormallySmooth) :
    Smooth (pullback.snd f j) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  refine top_le_iff.mp fun y _ => ?_
  rw [Scheme.Hom.mem_smoothLocus]
  have hx : f (pullback.fst f j y) ∈ Set.range j := by
    refine ⟨pullback.snd f j y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
  have h1 := h _ hx
  have e2 := Scheme.Hom.stalkMap_comp (pullback.fst f j) f y
  have e3 := Scheme.Hom.stalkMap_congr_hom (pullback.fst f j ≫ f) (pullback.snd f j ≫ j) pullback.condition y
  have e1 := Scheme.Hom.stalkMap_comp (pullback.snd f j) j y
  have key : ∀ {A B : CommRingCat.{u}} (φ ψ : A ⟶ B), φ = ψ → (φ.hom.FormallySmooth ↔ ψ.hom.FormallySmooth) := by
    rintro A B φ ψ rfl; exact Iff.rfl
  have h2 : ((pullback.fst f j ≫ f).stalkMap y).hom.FormallySmooth :=
    (key _ _ e2).mpr ((RingHom.FormallySmooth.respectsIso.cancel_right_isIso _ _).mpr h1)
  have h3 := (RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _).mp ((key _ _ e3).mp h2)
  exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _).mp ((key _ _ e1).mp h3)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
