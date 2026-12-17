import Mathlib

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

variable {K : Type u} [Field K]

section Spec

variable {B : Type u} [CommRing B] [IsDomain B] (j : B →+* K) (hj : Function.Injective j)

@[instance_reducible] noncomputable def algebraSpecFunctionFieldOfDomain (B : Type u) [CommRing B] [IsDomain B] :
    Algebra B (Spec (.of B)).functionField :=
  @instAlgebraCarrierFunctionFieldSpec (CommRingCat.of B) ‹IsDomain B›

theorem isFractionRing_specFunctionFieldOfDomain (B : Type u) [CommRing B] [IsDomain B] :
    @IsFractionRing B _ (Spec (.of B)).functionField _ (algebraSpecFunctionFieldOfDomain B) :=
  @functionField_isFractionRing_of_affine (.of B) ‹_›

noncomputable def specFunctionFieldLift : (Spec (.of B)).functionField →+* K :=
  letI := algebraSpecFunctionFieldOfDomain B; haveI := isFractionRing_specFunctionFieldOfDomain B
  IsFractionRing.lift (A := B) hj

theorem specFunctionFieldLift_algebraMap (b : B) :
    letI := algebraSpecFunctionFieldOfDomain B
    specFunctionFieldLift j hj (algebraMap B (Spec (.of B)).functionField b) = j b := by
  letI := algebraSpecFunctionFieldOfDomain B; haveI := isFractionRing_specFunctionFieldOfDomain B
  exact IsFractionRing.lift_algebraMap hj b

theorem specFunctionFieldLift_toStalk (y : Spec (.of B)) (b : B) :
    specFunctionFieldLift j hj (algebraMap ((Spec (.of B)).presheaf.stalk y) (Spec (.of B)).functionField
      (StructureSheaf.toStalk B y b)) = j b := by
  have h1 : algebraMap ((Spec (.of B)).presheaf.stalk y) (Spec (.of B)).functionField
      (StructureSheaf.toStalk B y b) = StructureSheaf.toStalk B (genericPoint (Spec (.of B))) b :=
    StructureSheaf.toStalk_stalkSpecializes_apply _ b
  rw [h1]
  exact specFunctionFieldLift_algebraMap j hj b

theorem specFunctionFieldLift_germ_naturality {B' : Type u} [CommRing B'] [IsDomain B'] (j' : B' →+* K) (hj' : Function.Injective j')
    (f : B →+* B') (hf : j'.comp f = j) (V : (Spec (.of B)).Opens) [Nonempty V]
    [Nonempty (Spec.map (CommRingCat.ofHom f) ⁻¹ᵁ V)] (t : Γ(Spec (.of B), V)) :
    specFunctionFieldLift j' hj' ((Spec (.of B')).germToFunctionField _ ((Spec.map (CommRingCat.ofHom f)).app V t)) =
      specFunctionFieldLift j hj ((Spec (.of B)).germToFunctionField V t) := by
  let g := Spec.map (CommRingCat.ofHom f)
  have hne : Nonempty (g ⁻¹ᵁ V) := ‹_›
  have hη' : genericPoint (Spec (.of B')) ∈ g ⁻¹ᵁ V :=
    ((genericPoint_spec (Spec (.of B'))).mem_open_set_iff (g ⁻¹ᵁ V).isOpen).mpr (by simpa using hne)
  have key : ∀ a : (Spec (.of B)).presheaf.stalk (g (genericPoint (Spec (.of B')))),
      specFunctionFieldLift j' hj' ((g.stalkMap (genericPoint (Spec (.of B')))).hom a) =
        specFunctionFieldLift j hj (algebraMap _ (Spec (.of B)).functionField a) := by
    let x := g (genericPoint (Spec (.of B')))
    have := x.isPrime
    letI : Algebra B ((Spec (.of B)).presheaf.stalk x) := StructureSheaf.stalkAlgebra B x
    haveI : IsLocalization.AtPrime ((Spec (.of B)).presheaf.stalk x) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk B x
    have hext : (specFunctionFieldLift j' hj').comp (g.stalkMap (genericPoint (Spec (.of B')))).hom =
        (specFunctionFieldLift j hj).comp (algebraMap _ (Spec (.of B)).functionField) := by
      refine IsLocalization.ringHom_ext x.asIdeal.primeCompl ?_
      ext b
      change specFunctionFieldLift j' hj' ((g.stalkMap _).hom (StructureSheaf.toStalk B x b)) =
        specFunctionFieldLift j hj (algebraMap ((Spec (.of B)).presheaf.stalk x) (Spec (.of B)).functionField
          (StructureSheaf.toStalk B x b))
      rw [specFunctionFieldLift_toStalk]
      have h2 : (g.stalkMap (genericPoint (Spec (.of B')))).hom (StructureSheaf.toStalk B x b) =
          StructureSheaf.toStalk B' (genericPoint (Spec (.of B'))) (f b) :=
        stalkMap_toStalk_apply (CommRingCat.ofHom f) _ b
      rw [h2]
      have h3 := specFunctionFieldLift_algebraMap j' hj' (f b)
      rw [← RingHom.comp_apply j' f, hf] at h3
      exact h3
    intro a
    exact RingHom.congr_fun hext a
  have e1 : (Spec (.of B')).germToFunctionField _ (g.app V t) =
      (g.stalkMap (genericPoint (Spec (.of B')))).hom ((Spec (.of B)).presheaf.germ V _ hη' t) :=
    (Scheme.Hom.germ_stalkMap_apply g V _ hη' t).symm
  rw [e1, key]
  exact congrArg (specFunctionFieldLift j hj) (Scheme.algebraMap_germ_eq_germToFunctionField (X := Spec (.of B)) (U := V)
    (x := g (genericPoint (Spec (.of B')))) hη' t)

theorem range_specFunctionFieldLift_stalk (y : Spec (.of B)) :
    Set.range (fun a : (Spec (.of B)).presheaf.stalk y =>
      specFunctionFieldLift j hj (algebraMap ((Spec (.of B)).presheaf.stalk y) (Spec (.of B)).functionField a)) =
    {z | ∃ a b : B, b ∉ y.asIdeal ∧ z = j a / j b} := by
  have := y.isPrime
  letI : Algebra B ((Spec (.of B)).presheaf.stalk y) := StructureSheaf.stalkAlgebra B y
  haveI : IsLocalization.AtPrime ((Spec (.of B)).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk B y
  let ψ : (Spec (.of B)).presheaf.stalk y →+* K :=
    (specFunctionFieldLift j hj).comp (algebraMap ((Spec (.of B)).presheaf.stalk y) (Spec (.of B)).functionField)
  have hψ : ∀ b : B, ψ (algebraMap B _ b) = j b := fun b => specFunctionFieldLift_toStalk j hj y b
  have hmk : ∀ (a : B) (b : y.asIdeal.primeCompl), ψ (IsLocalization.mk' _ a b) = j a / j b := by
    intro a b
    have hb0 : j b ≠ 0 := by
      rw [map_ne_zero_iff _ hj]
      intro h
      exact b.2 (h ▸ y.asIdeal.zero_mem)
    rw [eq_div_iff hb0, ← hψ, ← hψ, ← map_mul, IsLocalization.mk'_spec]
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨x, b⟩, rfl⟩ := IsLocalization.mk'_surjective y.asIdeal.primeCompl a
    exact ⟨x, b, b.2, hmk x b⟩
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨IsLocalization.mk' _ a (⟨b, hb⟩ : y.asIdeal.primeCompl), hmk a ⟨b, hb⟩⟩

end Spec

theorem functionField_ringHom_ext_of_germ {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (α β : X.functionField →+* K)
    (h : ∀ (U : X.Opens) [Nonempty U] (t : Γ(X, U)),
      α (X.germToFunctionField U t) = β (X.germToFunctionField U t)) : α = β := by
  ext z
  obtain ⟨U, hU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf z
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact h U t

theorem range_stalk_in_field_of_isOpenImmersion {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] (ι : Y ⟶ X)
    [IsOpenImmersion ι] (α : X.functionField →+* K) (β : Y.functionField →+* K)
    (h : ∀ (U : X.Opens) [Nonempty U] [Nonempty (ι ⁻¹ᵁ U)] (t : Γ(X, U)),
      α (X.germToFunctionField U t) = β (Y.germToFunctionField (ι ⁻¹ᵁ U) (ι.app U t))) (y : Y) :
    Set.range (fun a : X.presheaf.stalk (ι y) => α (algebraMap _ X.functionField a)) =
      Set.range (fun b : Y.presheaf.stalk y => β (algebraMap _ Y.functionField b)) := by
  have key : ∀ a : X.presheaf.stalk (ι y),
      α (algebraMap _ X.functionField a) = β (algebraMap _ Y.functionField (ι.stalkMap y a)) := by
    intro a
    obtain ⟨U, hU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf a
    have : Nonempty U := ⟨⟨_, hU⟩⟩
    have : Nonempty (ι ⁻¹ᵁ U) := ⟨⟨y, hU⟩⟩
    rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.Hom.germ_stalkMap_apply, h U t]
    exact congrArg β (Scheme.algebraMap_germ_eq_germToFunctionField (X := Y) (U := ι ⁻¹ᵁ U) (x := y) hU _).symm
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, (key a).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨(inv (ι.stalkMap y)).hom b, ?_⟩
    simp only [key]
    congr 2
    exact IsIso.inv_hom_id_apply _ _

end Foliation.Curves.GaloisCharts
