import Desingularization.SemistableReductionOfLogResolution

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.ResidueCharZero

lemma top_isEffectiveCartier (T : Scheme.{u}) : IsEffectiveCartier (⊤ : T.IdealSheafData) := by
  intro t
  obtain ⟨_, ⟨V, hV, rfl⟩, htV, -⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ t) isOpen_univ
  exact ⟨⟨V, hV⟩, 1, htV, one_mem _, by simp⟩

lemma comap_eq_top_of_forall_notMem {T X : Scheme.{u}} (J : X.IdealSheafData) (g : T ⟶ X)
    (h : ∀ t, g t ∉ J.support) : J.comap g = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  apply TopologicalSpace.Closeds.ext
  ext t
  simpa using h t

theorem blowupIsoAwayFromCentre : BlowupIsoAwayFromCentre.{u} := by
  intro X W π J hπ U hU
  have hU' : ∀ x, x ∈ U → x ∉ J.support := fun x hx hxJ => hU x hxJ hx
  obtain ⟨s, hs, -⟩ := hπ.2 U U.ι (by
    rw [comap_eq_top_of_forall_notMem J U.ι (fun t => hU' _ t.2)]
    exact top_isEffectiveCartier _)
  have hrange : Set.range s ⊆ Set.range (π ⁻¹ᵁ U).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    show π (s t) ∈ U
    rw [← Scheme.Hom.comp_apply, hs]
    exact t.2
  let t := IsOpenImmersion.lift (π ⁻¹ᵁ U).ι s hrange
  have ht : t ≫ (π ⁻¹ᵁ U).ι = s := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨h₀, -, huniq⟩ := hπ.2 _ ((π ⁻¹ᵁ U).ι ≫ π) (by
    rw [comap_eq_top_of_forall_notMem J _ (fun w => by rw [Scheme.Hom.comp_apply]; exact hU' _ w.2)]
    exact top_isEffectiveCartier _)
  refine ⟨⟨t, ?_, ?_⟩⟩
  · rw [← cancel_mono (π ⁻¹ᵁ U).ι, Category.assoc, ht, Category.id_comp]
    have h1 : ((π ∣_ U) ≫ s) ≫ π = (π ⁻¹ᵁ U).ι ≫ π := by
      rw [Category.assoc, hs, morphismRestrict_ι]
    exact (huniq _ h1).trans (huniq _ rfl).symm
  · rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ht, hs, Category.id_comp]

end Desingularization.ResidueCharZero
