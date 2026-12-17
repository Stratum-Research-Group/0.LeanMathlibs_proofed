import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.LiftsOfRestrictionIsomorphisms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.eq_of_isIso_restrict {Z Y X : Scheme.{u}} (q : Y ⟶ X) (G : X.Opens) [IsIso (q ∣_ G)] (h₁ h₂ : Z ⟶ Y)
    (r₁ : ∀ z, q (h₁ z) ∈ G) (r₂ : ∀ z, q (h₂ z) ∈ G) (e : h₁ ≫ q = h₂ ≫ q) : h₁ = h₂ := by
  have s₁ : Set.range h₁ ⊆ Set.range (q ⁻¹ᵁ G).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact r₁ z
  have s₂ : Set.range h₂ ⊆ Set.range (q ⁻¹ᵁ G).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact r₂ z
  set b₁ := IsOpenImmersion.lift (q ⁻¹ᵁ G).ι h₁ s₁
  set b₂ := IsOpenImmersion.lift (q ⁻¹ᵁ G).ι h₂ s₂
  have f₁ : b₁ ≫ (q ⁻¹ᵁ G).ι = h₁ := IsOpenImmersion.lift_fac _ _ _
  have f₂ : b₂ ≫ (q ⁻¹ᵁ G).ι = h₂ := IsOpenImmersion.lift_fac _ _ _
  have key : (b₁ ≫ (q ∣_ G)) ≫ G.ι = (b₂ ≫ (q ∣_ G)) ≫ G.ι := by
    simp only [Category.assoc, morphismRestrict_ι]
    rw [← Category.assoc, f₁, ← Category.assoc, f₂, e]
  have hb : b₁ = b₂ := by
    rw [cancel_mono, cancel_mono] at key
    exact key
  rw [← f₁, ← f₂, hb]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.exists_lift_of_isIso_restrict {Z Y X : Scheme.{u}} (q : Y ⟶ X) (G : X.Opens) [IsIso (q ∣_ G)] (g : Z ⟶ X)
    (r : ∀ z, g z ∈ G) : ∃ h : Z ⟶ Y, h ≫ q = g ∧ ∀ z, q (h z) ∈ G := by
  have s : Set.range g ⊆ Set.range G.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact r z
  have hfac : (IsOpenImmersion.lift G.ι g s ≫ inv (q ∣_ G) ≫ (q ⁻¹ᵁ G).ι) ≫ q = g := by
    simp only [Category.assoc]
    rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc, IsOpenImmersion.lift_fac]
  refine ⟨IsOpenImmersion.lift G.ι g s ≫ inv (q ∣_ G) ≫ (q ⁻¹ᵁ G).ι, hfac, ?_⟩
  intro z
  have hz : q ((IsOpenImmersion.lift G.ι g s ≫ inv (q ∣_ G) ≫ (q ⁻¹ᵁ G).ι) z) = g z := by
    rw [← Scheme.Hom.comp_apply, hfac]
  rw [hz]
  exact r z

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.LiftsOfRestrictionIsomorphisms
