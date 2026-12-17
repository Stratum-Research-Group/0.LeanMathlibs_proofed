import Mathlib
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction

theorem card_le_of_isAlgebraic {R A : Type u} [Field R] [CommRing A] [IsDomain A] [Algebra R A]
    {m s : ℕ} (x : Fin m → A) (z : Fin s → A) (hx : AlgebraicIndependent R x)
    (hxz : ∀ i, IsAlgebraic (Algebra.adjoin R (Set.range z)) (x i)) : m ≤ s := by
  have : FaithfulSMul R A :=
    (faithfulSMul_iff_algebraMap_injective R A).2 (algebraMap R A).injective
  set M := AlgebraicIndependent.matroid R A
  have hI : M.Indep (Set.range x) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hx.to_subtype_range
  have hsub : Set.range x ⊆ M.closure (Set.range z) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact hxz i
  have h1 := hI.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h1
  have h2 := h1.trans (M.eRk_le_encard _)
  have h3 : (Set.range x).encard = m := by
    rw [← Set.image_univ, hx.injective.injOn.encard_image]
    simp
  have h4 : (Set.range z).encard ≤ s := by
    calc (Set.range z).encard ≤ (Set.univ : Set (Fin s)).encard := by
          rw [← Set.image_univ]
          exact Set.encard_image_le _ _
      _ = s := by simp
  have h5 := h3 ▸ h2.trans h4
  exact_mod_cast h5

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
