import Foliation.Curves.GaloisCharts.IsoOverDenseOpen

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Foliation.Curves.GaloisCharts

theorem isIso_stalkSpecializes_of_eq {X : TopCat.{u}} (F : X.Presheaf CommRingCat.{u}) {x y : X} (h : x = y) :
    IsIso (F.stalkSpecializes (Inseparable.of_eq h).specializes) := by
  subst h
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  infer_instance

section
variable {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] (π : Y ⟶ X)

noncomputable def functionFieldMapOfGenericPoint (hη : π (genericPoint Y) = genericPoint X) : X.functionField ⟶ Y.functionField :=
  X.presheaf.stalkSpecializes (Inseparable.of_eq hη).specializes ≫ π.stalkMap (genericPoint Y)

theorem functionFieldMapOfGenericPoint_germ (hη : π (genericPoint Y) = genericPoint X) (U : X.Opens) [Nonempty U]
    [Nonempty (π ⁻¹ᵁ U)] (s : Γ(X, U)) :
    (functionFieldMapOfGenericPoint π hη).hom (X.germToFunctionField U s) = Y.germToFunctionField (π ⁻¹ᵁ U) (π.app U s) := by
  have hU : genericPoint X ∈ U := by
    obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty U)
    show genericPoint X ∈ (U : Set X)
    rw [(genericPoint_spec X).mem_open_set_iff U.isOpen]
    exact ⟨x, trivial, hx⟩
  have hx : π (genericPoint Y) ∈ U := hη ▸ hU
  have e1 : X.germToFunctionField U ≫ functionFieldMapOfGenericPoint π hη = π.app U ≫ Y.germToFunctionField (π ⁻¹ᵁ U) := by
    unfold functionFieldMapOfGenericPoint Scheme.germToFunctionField
    rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]
  exact congrArg (fun g => g.hom s) e1

theorem isIso_functionFieldMapOfGenericPoint (S : X.Opens) (hS : IsIso (π ∣_ S)) (hmem : genericPoint Y ∈ π ⁻¹ᵁ S)
    (hη : π (genericPoint Y) = genericPoint X) : IsIso (functionFieldMapOfGenericPoint π hη) := by
  have h1 : IsIso ((π ∣_ S).stalkMap ⟨genericPoint Y, hmem⟩) :=
    ((isIso_iff_isIso_stalkMap (π ∣_ S)).mp hS).2 _
  have h2 : IsIso (π.stalkMap (genericPoint Y)) :=
    ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
      (morphismRestrictStalkMap π S ⟨genericPoint Y, hmem⟩)).mp h1
  have h3 := isIso_stalkSpecializes_of_eq X.presheaf hη
  unfold functionFieldMapOfGenericPoint
  infer_instance

theorem exists_functionFieldEquiv_germ_of_isIso_restrict (S : X.Opens) (hne : (S : Set X).Nonempty) (hS : IsIso (π ∣_ S)) :
    ∃ e : X.functionField ≃+* Y.functionField,
      ∀ (U : X.Opens) [Nonempty U] [Nonempty (π ⁻¹ᵁ U)] (s : Γ(X, U)),
        e (X.germToFunctionField U s) = Y.germToFunctionField (π ⁻¹ᵁ U) (π.app U s) := by
  have hη := map_genericPoint_of_isIso_restrict π S hne hS
  have hmem := genericPoint_mem_preimage_of_isIso_restrict π S hne hS
  have hiso := isIso_functionFieldMapOfGenericPoint π S hS hmem hη
  have hbij : Function.Bijective (functionFieldMapOfGenericPoint π hη).hom :=
    (ConcreteCategory.isIso_iff_bijective (functionFieldMapOfGenericPoint π hη)).mp hiso
  exact ⟨RingEquiv.ofBijective (functionFieldMapOfGenericPoint π hη).hom hbij, fun U _ _ s => functionFieldMapOfGenericPoint_germ π hη U s⟩

end

noncomputable def transportDerivation' {k K L : Type*} [CommRing k] [CommRing K] [CommRing L] [Algebra k K]
    [Algebra k L] (e : K ≃+* L) (he : ∀ c : k, e (algebraMap k K c) = algebraMap k L c)
    (D : Derivation k K K) : Derivation k L L where
  toFun y := (AlgEquiv.ofRingEquiv he) (D ((AlgEquiv.ofRingEquiv he).symm y))
  map_add' a b := by simp
  map_smul' c y := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change (AlgEquiv.ofRingEquiv he) (D ((AlgEquiv.ofRingEquiv he).symm (a * b))) =
      a * (AlgEquiv.ofRingEquiv he) (D ((AlgEquiv.ofRingEquiv he).symm b)) +
      b * (AlgEquiv.ofRingEquiv he) (D ((AlgEquiv.ofRingEquiv he).symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]

theorem transportDerivation_apply' {k K L : Type*} [CommRing k] [CommRing K] [CommRing L] [Algebra k K]
    [Algebra k L] (e : K ≃+* L) (he : ∀ c : k, e (algebraMap k K c) = algebraMap k L c)
    (D : Derivation k K K) (a : K) : transportDerivation' e he D (e a) = e (D a) := by
  show (AlgEquiv.ofRingEquiv he) (D ((AlgEquiv.ofRingEquiv he).symm (e a))) = e (D a)
  have : (AlgEquiv.ofRingEquiv he).symm (e a) = a := (AlgEquiv.ofRingEquiv he).symm_apply_apply a
  rw [this]
  rfl

theorem transportDerivation_ne_zero {k K L : Type*} [CommRing k] [CommRing K] [CommRing L] [Algebra k K]
    [Algebra k L] (e : K ≃+* L) (he : ∀ c : k, e (algebraMap k K c) = algebraMap k L c)
    (D : Derivation k K K) (hD : D ≠ 0) : transportDerivation' e he D ≠ 0 := by
  intro h
  apply hD
  ext a
  have := transportDerivation_apply' e he D a
  rw [h, Derivation.zero_apply] at this
  simpa using this.symm

end Foliation.Curves.GaloisCharts
