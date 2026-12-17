import Desingularization.KummerCovers.ToricChart

open AlgebraicGeometry CategoryTheory Limits

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

def rankOneFunctional : Fin 1 → (Fin 1 → ℤ) →+ ℤ := fun _ => Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0

theorem rankOneFunctional_apply_one : ∀ i, rankOneFunctional i (fun _ => 1) = 1 := fun _ => rfl

theorem eq_zero_of_rankOneFunctional_eq_zero : ∀ a, (∀ i, rankOneFunctional i a = 0) → a = 0 := fun a h =>
  funext fun j => by rw [Fin.fin_one_eq_zero j]; exact h 0

noncomputable abbrev rankOneRelationIdeal (O' : Type u) [CommRing O'] (ϖ : O') : Ideal (AddMonoidAlgebra O' (monomialCone rankOneFunctional)) :=
  Ideal.span {AddMonoidAlgebra.single (⟨fun _ => 1, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.rankOneFunctional_apply_one⟩ : monomialCone rankOneFunctional) (1 : O') - algebraMap O' (AddMonoidAlgebra O' (monomialCone rankOneFunctional)) ϖ}

theorem eq_nsmul_generator_of_rankOne_cone (q : monomialCone rankOneFunctional) : q = (q.1 0).toNat • (⟨fun _ => 1, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.rankOneFunctional_apply_one⟩ : monomialCone rankOneFunctional) := by
  have h0 : 0 ≤ q.1 0 := q.2 0
  apply Subtype.ext
  funext j
  rw [Fin.fin_one_eq_zero j]
  simp [Int.toNat_of_nonneg h0]

theorem algebraMap_monoidAlgebra_quotient_surjective (O' : Type u) [CommRing O'] (ϖ : O') :
    Function.Surjective (algebraMap O' (AddMonoidAlgebra O' (monomialCone rankOneFunctional) ⧸ rankOneRelationIdeal O' ϖ)) := by
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  | single q c =>
    refine ⟨c * ϖ ^ (q.1 0).toNat, ?_⟩
    symm
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
    have hq : (AddMonoidAlgebra.single q c : AddMonoidAlgebra O' (monomialCone rankOneFunctional)) =
        algebraMap O' _ c * AddMonoidAlgebra.single (⟨fun _ => 1, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.rankOneFunctional_apply_one⟩ : monomialCone rankOneFunctional) (1 : O') ^ (q.1 0).toNat := by
      rw [AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        AddMonoidAlgebra.single_mul_single, zero_add, mul_one, ← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.eq_nsmul_generator_of_rankOne_cone]
      rfl
    rw [hq, map_mul, map_pow, ← mul_sub]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.2 (sub_dvd_pow_sub_pow _ _ _))

noncomputable def rankOneEval (O' : Type u) [CommRing O'] (ϖ : O') : AddMonoidAlgebra O' (monomialCone rankOneFunctional) →ₐ[O'] O' :=
  AddMonoidAlgebra.lift O' O' (monomialCone rankOneFunctional)
    ((powersHom O' ϖ).comp (AddMonoidHom.toMultiplicative
      { toFun := fun q => (q.1 0).toNat
        map_zero' := rfl
        map_add' := fun a b => Int.toNat_add (a.2 0) (b.2 0) }))

theorem eval_eq_zero_of_mem_rankOneRelationIdeal (O' : Type u) [CommRing O'] (ϖ : O') :
    ∀ p ∈ rankOneRelationIdeal O' ϖ, rankOneEval O' ϖ p = 0 := by
  intro p hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hp
  rw [map_mul, map_sub, AlgHom.commutes]
  simp [rankOneEval]

theorem algebraMap_monoidAlgebra_quotient_bijective (O' : Type u) [CommRing O'] (ϖ : O') :
    Function.Bijective (algebraMap O' (AddMonoidAlgebra O' (monomialCone rankOneFunctional) ⧸ rankOneRelationIdeal O' ϖ)) := by
  refine ⟨fun a b hab => ?_, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.algebraMap_monoidAlgebra_quotient_surjective O' ϖ⟩
  have key : ∀ c : O', Ideal.Quotient.liftₐ (rankOneRelationIdeal O' ϖ) (rankOneEval O' ϖ) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.eval_eq_zero_of_mem_rankOneRelationIdeal O' ϖ)
      (algebraMap O' _ c) = c := fun c => AlgHom.commutes _ c
  rw [← key a, ← key b, hab]

theorem exists_toricModel_rankOne_equiv_mvPolynomial (O' : Type u) [CommRing O'] (ϖ : O') (s : ℕ) :
    ∃ Φ : ToricModel O' (monomialCone rankOneFunctional) ⟨fun _ => 1, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.rankOneFunctional_apply_one⟩ s ϖ →+* MvPolynomial (Fin s) O',
      Function.Bijective Φ ∧ Φ.comp (algebraMap O' _) = MvPolynomial.C := by
  let e := (RingEquiv.ofBijective _ (algebraMap_monoidAlgebra_quotient_bijective O' ϖ)).symm
  refine ⟨(MvPolynomial.mapEquiv (Fin s) e).toRingHom, (MvPolynomial.mapEquiv (Fin s) e).bijective, ?_⟩
  refine RingHom.ext fun c => ?_
  change MvPolynomial.map e.toRingHom (MvPolynomial.C (algebraMap O' _ c)) = _
  rw [MvPolynomial.map_C]
  congr 1
  exact (RingEquiv.ofBijective _ (algebraMap_monoidAlgebra_quotient_bijective O' ϖ)).symm_apply_apply c

theorem mvPolynomial_map_etale_of_etale {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Etale)
    (n : ℕ) : (MvPolynomial.map f : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) S).Etale := by
  let := f.toAlgebra
  let : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) S) := MvPolynomial.algebraMvPolynomial
  exact RingHom.Etale.isStableUnderBaseChange R S (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) S) hf

theorem toricChartAt_of_smooth (O' : Type u) [CommRing O'] {ϖ : O'} (hϖ : Irreducible ϖ) {V : Scheme.{u}}
    (g : V ⟶ Spec (CommRingCat.of O')) (U0 : V.Opens) (hs : Smooth (U0.ι ≫ g)) (v : V) (hv : v ∈ U0) :
    ToricChartAt O' g v := by
  obtain ⟨U, hU, V1, hV1, hx, e, hst⟩ := Smooth.exists_isStandardSmooth (U0.ι ≫ g) ⟨v, hv⟩
  obtain ⟨n, φ, hφC, hφ⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial hst
  have hUle : U ≤ (𝟙 (Spec (CommRingCat.of O'))) ⁻¹ᵁ ⊤ := le_top
  let r := Scheme.Hom.appLE (𝟙 (Spec (CommRingCat.of O'))) ⊤ U hUle
  have hret : r.hom.Etale := HasRingHomProperty.appLE (P := @Etale) (𝟙 _) inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ hUle
  let ρ : O' →+* Γ(Spec (CommRingCat.of O'), U) := r.hom.comp (Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom
  have hρ : ρ.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of O')).inv)) hret
  obtain ⟨Φ, hΦ, hΦC⟩ := exists_toricModel_rankOne_equiv_mvPolynomial O' ϖ n
  let ψ := (φ.comp (MvPolynomial.map ρ)).comp Φ
  have hψ : ψ.Etale := RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective hΦ)
    (RingHom.Etale.stableUnderComposition _ _ (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.mvPolynomial_map_etale_of_etale ρ hρ _) hφ)
  have hψS : Etale (Spec.map (CommRingCat.ofHom ψ)) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hψ
  refine ⟨U0.ι ''ᵁ V1, 1, 1, n, rankOneFunctional, fun _ => 1, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.rankOneFunctional_apply_one, ϖ,
    (U0.ι.isoImage V1).inv ≫ hV1.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ), ⟨⟨v, hv⟩, hx, rfl⟩, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.eq_zero_of_rankOneFunctional_eq_zero, hϖ,
    ?_, ?_⟩
  · have i1 : Etale (U0.ι.isoImage V1).inv := inferInstance
    have i2 : Etale hV1.isoSpec.hom := inferInstance
    exact @Etale.etale_comp _ _ _ _ _ i1 (@Etale.etale_comp _ _ _ _ _ i2 hψS)
  have key : ψ.comp (algebraMap O' (ToricModel O' (monomialCone rankOneFunctional) ⟨fun _ => 1, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.rankOneFunctional_apply_one⟩ n ϖ)) =
      ((U0.ι ≫ g).appLE U V1 e).hom.comp ρ := by
    change ((φ.comp (MvPolynomial.map ρ)).comp Φ).comp _ = _
    rw [RingHom.comp_assoc, hΦC, RingHom.comp_assoc, MvPolynomial.map_comp_C, ← RingHom.comp_assoc, hφC]
  have h1 : Spec.map (CommRingCat.ofHom ψ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap O' (ToricModel O' (monomialCone rankOneFunctional) ⟨fun _ => 1, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.rankOneFunctional_apply_one⟩ n ϖ))) =
      Spec.map ((U0.ι ≫ g).appLE U V1 e) ≫ hU.fromSpec := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, key, CommRingCat.ofHom_comp, Spec.map_comp]
    congr 1
    rw [← Category.comp_id hU.fromSpec,
      ← IsAffineOpen.SpecMap_appLE_fromSpec (𝟙 (Spec (CommRingCat.of O'))) (isAffineOpen_top _) hU hUle,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have h2 : (U0.ι.isoImage V1).inv ≫ V1.ι ≫ U0.ι = (U0.ι ''ᵁ V1).ι := by
    rw [Iso.inv_comp_eq, Scheme.Hom.isoImage_hom_ι]
  have h3 : hV1.isoSpec.hom ≫ Spec.map ((U0.ι ≫ g).appLE U V1 e) ≫ hU.fromSpec = V1.ι ≫ U0.ι ≫ g := by
    rw [IsAffineOpen.SpecMap_appLE_fromSpec (U0.ι ≫ g) hU hV1 e, ← Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec]
  have h4 : (U0.ι.isoImage V1).inv ≫ V1.ι ≫ U0.ι ≫ g = (U0.ι ''ᵁ V1).ι ≫ g := by
    rw [← h2]; simp only [Category.assoc]
  calc _ = (U0.ι.isoImage V1).inv ≫ hV1.isoSpec.hom ≫ (Spec.map ((U0.ι ≫ g).appLE U V1 e) ≫ hU.fromSpec) := by
        simp only [Category.assoc]
        exact congrArg (fun k => (U0.ι.isoImage V1).inv ≫ hV1.isoSpec.hom ≫ k) h1
    _ = _ := by rw [h3, h4]

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
