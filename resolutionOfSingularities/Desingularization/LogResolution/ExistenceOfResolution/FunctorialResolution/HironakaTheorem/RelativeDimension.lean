import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SequenceConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RelativeDimension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RelativeDimension.exists_isStandardSmoothOfRelativeDimension {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) (hg : g.IsStandardSmooth) :
    ∃ n : ℕ, g.IsStandardSmoothOfRelativeDimension n := by
  let := g.toAlgebra
  have h : Algebra.IsStandardSmooth R S := hg
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h.out
  exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.smooth_locally_of_relative_dimension : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SmoothLocallyOfRelativeDimension.{u} := by
  intro X Y f _ x
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := Smooth.exists_isStandardSmooth f x
  obtain ⟨n, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RelativeDimension.exists_isStandardSmoothOfRelativeDimension _ hf
  have : IsAffine V := hV
  have e₂ : (⊤ : (V : Scheme.{u}).Opens) ≤ V.ι ⁻¹ᵁ V := V.ι_preimage_self.ge
  have e' : (⊤ : (V : Scheme.{u}).Opens) ≤ (V.ι ≫ f) ⁻¹ᵁ U :=
    e₂.trans ((TopologicalSpace.Opens.map V.ι.base).map (homOfLE e)).le
  refine ⟨V, n, hx, ⟨fun v => ⟨U, hU, ⊤, isAffineOpen_top _, trivial, e', ?_⟩⟩⟩
  have heq : (V.ι ≫ f).appLE U ⊤ e' = f.appLE U V e ≫ V.ι.appLE V ⊤ e₂ :=
    (Scheme.Hom.appLE_comp_appLE V.ι f U V ⊤ e e₂).symm
  rw [heq, CommRingCat.hom_comp]
  let E := (asIso (V.ι.appLE V ⊤ e₂)).commRingCatIsoToRingEquiv
  have h0 : RingHom.IsStandardSmoothOfRelativeDimension 0 (E : Γ(X, V) →+* Γ(V, ⊤)) :=
    RingHom.IsStandardSmoothOfRelativeDimension.equiv E
  have h1 := h0.comp hn
  rw [Nat.zero_add] at h1
  exact h1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RelativeDimension
