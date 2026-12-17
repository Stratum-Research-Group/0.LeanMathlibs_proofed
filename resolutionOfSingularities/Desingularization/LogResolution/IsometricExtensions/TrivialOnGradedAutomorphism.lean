import Desingularization.LogResolution.IsometricExtensions.SphericallyCompleteOrthonormalFamily
open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

theorem exists_algEquiv_trivialOnGraded_comp_eq {k L Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField Q]
    [IsUltrametricDist Q] [Algebra k Q] [IsAlgClosed Q] (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q)
    (hSmallEmbeddingExtends : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) (η₀ η₁ : L →ₐ[k] Q)
    (hnear : ∀ h : L, h ≠ 0 → ‖η₁ h - η₀ h‖ < ‖η₀ h‖) :
    ∃ g : Q ≃ₐ[k] Q, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ ∀ h, g (η₀ h) = η₁ h := by
  classical
  set f₀ : L →+* Q := η₀.toRingHom with hf₀
  have hinj : Function.Injective f₀.rangeRestrictField := by
    intro a b hab
    have := congrArg (fun x : f₀.fieldRange => (x : Q)) hab
    exact f₀.injective this
  have hsurj : Function.Surjective f₀.rangeRestrictField := by
    rintro ⟨x, hx⟩
    obtain ⟨h, rfl⟩ := RingHom.mem_fieldRange.1 hx
    exact ⟨h, rfl⟩
  set e : L ≃+* f₀.fieldRange := RingEquiv.ofBijective f₀.rangeRestrictField ⟨hinj, hsurj⟩ with he
  have he_coe : ∀ h, ((e h : f₀.fieldRange) : Q) = η₀ h := fun h => rfl
  set σ : f₀.fieldRange →+* Q := η₁.toRingHom.comp e.symm.toRingHom with hσ
  have hσx : ∀ x : f₀.fieldRange, x ≠ 0 → ‖σ x - x‖ < ‖(x : Q)‖ := by
    intro x hx
    obtain ⟨h, rfl⟩ := e.surjective x
    have hh : h ≠ 0 := by rintro rfl; exact hx (map_zero e)
    have : σ (e h) = η₁ h := by simp [σ]
    rw [this, he_coe]
    exact hnear h hh
  obtain ⟨ρ, hρ1, hρ2⟩ := hSmallEmbeddingExtends Q hsph f₀.fieldRange σ hσx
  have hρη : ∀ h, ρ (η₀ h) = η₁ h := by
    intro h
    have := hρ2 (e h)
    rw [he_coe] at this
    rw [this, hσ]
    show η₁ (e.symm (e h)) = η₁ h
    rw [RingEquiv.symm_apply_apply]
  let g : Q ≃ₐ[k] Q := AlgEquiv.ofRingEquiv (f := ρ) fun c => by
    rw [← η₀.commutes c, hρη, η₁.commutes]
    exact (η₀.commutes c).symm
  exact ⟨g, fun a ha => hρ1 a ha, hρη⟩

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds
