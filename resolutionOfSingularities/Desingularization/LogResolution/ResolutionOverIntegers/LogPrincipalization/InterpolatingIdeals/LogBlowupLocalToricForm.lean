import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.BlowupModelSeparated
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) : Dominates R'' R :=
  ⟨h2.1.trans h1.1, fun _ h => h1.2 (h2.2 h)⟩

theorem spanIn_spanIn_of_le {R₁ R' : Subalgebra k K} (h : R₁ ≤ R') (S : Set K) :
    spanIn R' (spanIn R₁ S) = spanIn R' S := by
  unfold spanIn
  apply le_antisymm
  · apply Submodule.span_le.2
    intro x hx
    simp only [SetLike.mem_coe] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul r y _ hy =>
      have : (r • y : K) = (⟨r, h r.2⟩ : R') • y := rfl
      rw [this]; exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem pullback_eq_spanIn_of_dominates {X : PointSpace k K} (hX : IsNormalVariety X) (π : IdealSheaf k K) {R₁ R' W' R₀ : Subalgebra k K}
    (hW' : ∀ x : K, x ∈ W' ∨ x⁻¹ ∈ W') (h1 : Dominates W' R') (h2 : Dominates R' R₁) (h0 : R₀ ∈ X)
    (h3 : Dominates R₁ R₀) : pullback X π R' = spanIn R' (pullback X π R₁) := by
  unfold pullback
  rw [spanIn_spanIn_of_le h2.1]
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    have : R = R₀ := hX.2 R hR R₀ h0 W' hW' (dominates_trans h1 hd) (dominates_trans h1 (dominates_trans h2 h3))
    subst this
    exact ⟨R, hR, h3, hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, dominates_trans h2 hd, hf⟩

theorem isLocalToricForm_self (π : IdealSheaf k K) (R : Subalgebra k K) : IsLocalToricForm R (boundaryMonoid π R) π R := by
  refine ⟨fun f hf => ⟨f, ?_, 1, ?_, ?_, by simp⟩, fun m hm => ⟨1, m, ?_, ?_, by simp⟩⟩
  · exact Algebra.subset_adjoin (Or.inl hf)
  · exact one_mem _
  · exact ⟨one_mem _, one_ne_zero, by simp⟩
  · exact ⟨one_mem _, one_ne_zero, by simp⟩
  · exact ⟨m, Submonoid.subset_closure hm, 1, one_mem _, one_ne_zero, by simp⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm
