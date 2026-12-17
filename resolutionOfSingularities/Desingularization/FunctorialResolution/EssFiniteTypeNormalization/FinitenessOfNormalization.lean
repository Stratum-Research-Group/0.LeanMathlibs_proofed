import Desingularization.FunctorialResolution.Ingredients.LocalNormalizationFiniteness
import Desingularization.FunctorialResolution.GenericPoints.Specialization
import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.TowerProperties
import Desingularization.FunctorialResolution.EssFiniteTypeNormalization.IntegralClosureFiniteness
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.EssFiniteTypeNormalization

open Desingularization.FunctorialResolution Desingularization.Functorial

lemma surjective_ΓSpecIso_inv (R : CommRingCat.{u}) : Function.Surjective (Scheme.ΓSpecIso R).inv.hom := by
  intro x
  exact ⟨(Scheme.ΓSpecIso R).hom.hom x, by simp⟩

private lemma appLE_fromSpecStalk_eq {X : Scheme.{u}} {V : X.Opens} {x : X} (hx : x ∈ V)
    (h : (⊤ : (Spec (X.presheaf.stalk x)).Opens) ≤ X.fromSpecStalk x ⁻¹ᵁ V) :
    (X.fromSpecStalk x).appLE V ⊤ h = X.presheaf.germ V x hx ≫ (Scheme.ΓSpecIso _).inv := by
  rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hx]
  simp only [Category.assoc, ← Functor.map_comp]
  have e : ∀ f : Opposite.op (⊤ : (Spec (X.presheaf.stalk x)).Opens) ⟶ Opposite.op ⊤,
      (Spec (X.presheaf.stalk x)).presheaf.map f = 𝟙 _ := by
    intro f
    rw [show f = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _), CategoryTheory.Functor.map_id]
  rw [e, Category.comp_id]

private lemma top_le_preimage_fromSpecStalk {X : Scheme.{u}} {V : X.Opens} {x : X} (hx : x ∈ V) :
    (⊤ : (Spec (X.presheaf.stalk x)).Opens) ≤ X.fromSpecStalk x ⁻¹ᵁ V := by
  intro y _
  have hy : (X.fromSpecStalk x).base y ⤳ x := by
    have := Set.mem_range_self (f := (X.fromSpecStalk x).base) y
    rw [Scheme.range_fromSpecStalk] at this
    exact this
  exact hy.mem_open V.isOpen hx

theorem finite_normalization_of_essFiniteType : Desingularization.FunctorialResolution.Ingredients.LocalNormalizationFinite.{u} := by
  intro k _ _ j R W w U
  obtain ⟨-, hRed⟩ := GenericPoints.towerLocalization_noetherian_reduced k j R W w
  obtain ⟨V, hV, hwV, -⟩ := exists_isAffineOpen_mem_and_subset (x := w) (U := ⊤) trivial
  have : LocallyOfFiniteType ((R.T W).toBase j) := by
    have := SmoothBaseChangeOfTower.tower_locallyOfFiniteType R W
    exact locallyOfFiniteType_of_comp _ W.structureMap
  have := W.locally_of_finite_type
  let α : k →+* Γ(W.scheme, V) :=
    (W.structureMap.appLE ⊤ V (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let β : Γ(W.scheme, V) →+* Γ(Spec (W.scheme.presheaf.stalk w), ⊤) :=
    ((W.scheme.fromSpecStalk w).appLE V ⊤ (top_le_preimage_fromSpecStalk hwV)).hom
  let φ : Γ(Spec (W.scheme.presheaf.stalk w), ⊤) →+* Γ(R.localScheme W w, U.1) :=
    ((pullback.snd ((R.T W).toBase j) (W.scheme.fromSpecStalk w)).appLE ⊤ U.1 (by simp; exact le_top)).hom
  have hα : α.FiniteType :=
    RingHom.FiniteType.comp (W.structureMap.finiteType_appLE (isAffineOpen_top _) hV _)
      (RingHom.FiniteType.of_surjective _ (surjective_ΓSpecIso_inv _))
  have hφ : φ.FiniteType :=
    (pullback.snd ((R.T W).toBase j) (W.scheme.fromSpecStalk w)).finiteType_appLE (isAffineOpen_top _) U.2 _
  have hβ : ∀ o, ∃ b s : Γ(W.scheme, V), IsUnit (β s) ∧ o * β s = β b := by
    intro o
    obtain ⟨z, rfl⟩ := surjective_ΓSpecIso_inv _ o
    have hβe : ∀ b, β b = (Scheme.ΓSpecIso _).inv.hom (W.scheme.presheaf.germ V w hwV b) := by
      intro b
      simp only [β, appLE_fromSpecStalk_eq hwV]
      rfl
    let _ : Algebra Γ(W.scheme, V) (W.scheme.presheaf.stalk w) :=
      TopCat.Presheaf.algebra_section_stalk W.scheme.presheaf ⟨w, hwV⟩
    have hloc := hV.isLocalization_stalk ⟨w, hwV⟩
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (hV.primeIdealOf ⟨w, hwV⟩).asIdeal.primeCompl z
    refine ⟨b, s, ?_, ?_⟩
    · rw [hβe]
      exact (IsLocalization.map_units (W.scheme.presheaf.stalk w) s).map _
    · rw [hβe, hβe, ← map_mul]
      congr 1
      exact IsLocalization.mk'_spec _ b s
  let _ : Algebra k Γ(R.localScheme W w, U.1) := ((φ.comp β).comp α).toAlgebra
  have := hRed
  exact finite_integralClosure_of_essFiniteType k _ (essFiniteType_of_finiteType_comp_localization α β φ hα hφ hβ)

end Desingularization.FunctorialResolution.EssFiniteTypeNormalization
