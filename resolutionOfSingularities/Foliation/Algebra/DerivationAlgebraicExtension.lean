import Foliation.Algebra.DerivationAlgebraicExtensionStatement

universe u v w x y

namespace Foliation.Algebra

open Polynomial

section Core

variable {R : Type*} {E : Type*} {F' : Type*} {M : Type*}
  [CommRing R] [Field E] [Field F'] [Algebra E F'] [Algebra R F']
  [AddCommGroup M] [Module F' M] [Module R M]

theorem derivation_aeval_of_map_algebraMap_eq_zero (D : Derivation R F' M) (h : ∀ c : E, D (algebraMap E F' c) = 0)
    (a : F') (p : E[X]) :
    D (aeval a p) = aeval a (derivative p) • D a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_smul]
  | monomial n c =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial, D.leibniz, h, smul_zero, add_zero,
      D.leibniz_pow, _root_.map_mul, _root_.map_natCast]
    rw [← Nat.cast_smul_eq_nsmul F', mul_smul, mul_smul]

theorem derivation_eq_zero_of_isSeparable (D : Derivation R F' M) (h : ∀ c : E, D (algebraMap E F' c) = 0)
    {a : F'} (ha : IsSeparable E a) : D a = 0 := by
  have h0 := derivation_aeval_of_map_algebraMap_eq_zero D h a (minpoly E a)
  rw [minpoly.aeval, _root_.map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (ha.aeval_derivative_ne_zero (minpoly.aeval E a))

theorem derivation_eq_zero_of_isAlgebraic [CharZero E] (D : Derivation R F' M)
    (h : ∀ c : E, D (algebraMap E F' c) = 0) {a : F'} (ha : IsAlgebraic E a) : D a = 0 :=
  derivation_eq_zero_of_isSeparable D h
    (PerfectField.separable_of_irreducible (minpoly.irreducible ha.isIntegral))

theorem derivation_eq_zero_of_mem_adjoin {F : Type*} [Field F] [Algebra F F'] (D : Derivation R F' M)
    (hF : ∀ c : F, D (algebraMap F F' c) = 0) (S : Set F') (hS : ∀ s ∈ S, D s = 0) :
    ∀ z ∈ IntermediateField.adjoin F S, D z = 0 := by
  let K : IntermediateField F F' :=
    { carrier := {z | D z = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        show D (a * b) = 0
        rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := D.map_one_eq_zero
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        show D (a + b) = 0
        rw [_root_.map_add, ha, hb, add_zero]
      zero_mem' := _root_.map_zero D
      algebraMap_mem' := hF
      inv_mem' := fun a (ha : D a = 0) => by
        show D a⁻¹ = 0
        rw [D.leibniz_inv, ha, smul_zero] }
  have hle : IntermediateField.adjoin F S ≤ K := IntermediateField.adjoin_le_iff.mpr hS
  exact fun z hz => hle hz

end Core

theorem isScalarTower_of_field_tower_module (R F F' M : Type*) [CommRing R] [Field F] [Field F']
    [Algebra R F] [Algebra R F'] [Algebra F F'] [IsScalarTower R F F']
    [AddCommGroup M] [Module F' M] [Module F M] [IsScalarTower F F' M]
    [Module R M] [IsScalarTower R F' M] : IsScalarTower R F M := by
  refine ⟨fun r f m => ?_⟩
  calc (r • f) • m = (algebraMap F F' (r • f)) • m := (algebraMap_smul F' _ m).symm
    _ = (r • algebraMap F F' f) • m := by
        rw [Algebra.smul_def, _root_.map_mul, ← IsScalarTower.algebraMap_apply R F F', Algebra.smul_def]
    _ = r • (algebraMap F F' f • m) := smul_assoc _ _ _
    _ = r • f • m := by rw [algebraMap_smul]

section Ext

variable {R : Type*} {F : Type*} {F' : Type*} {M : Type*}
  [CommRing R] [Field F] [Field F'] [CharZero F]
  [Algebra R F] [Algebra R F'] [Algebra F F'] [IsScalarTower R F F'] [Algebra.IsAlgebraic F F']
  [AddCommGroup M] [Module F' M] [Module F M] [IsScalarTower F F' M]
  [Module R M] [IsScalarTower R F' M]

theorem exists_derivation_extend_algebraic (D : Derivation R F M) :
    ∃ D' : Derivation R F' M, D'.compAlgebraMap F = D := by
  have := isScalarTower_of_field_tower_module R F F' M
  have : Algebra.FormallyEtale F F' := Algebra.FormallyEtale.of_isSeparable F F'
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R F F'
  let l : Ω[F'⁄R] →ₗ[F'] M :=
    (LinearMap.liftBaseChange F' D.liftKaehlerDifferential) ∘ₗ e.symm.toLinearMap
  refine ⟨l.compDer (KaehlerDifferential.D R F'), ?_⟩
  ext c
  simp [l, e, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem derivation_eq_of_compAlgebraMap_eq (D₁ D₂ : Derivation R F' M)
    (h : D₁.compAlgebraMap F = D₂.compAlgebraMap F) : D₁ = D₂ := by
  have hk : ∀ c : F, (D₁ - D₂) (algebraMap F F' c) = 0 := fun c => by
    have := congrArg (fun D : Derivation R F M => D c) h
    simpa [sub_eq_zero] using this
  rw [← sub_eq_zero]
  ext a
  simpa using derivation_eq_zero_of_isAlgebraic (D₁ - D₂) hk (Algebra.IsAlgebraic.isAlgebraic a)

end Ext

theorem derivationExtendsUniquelyAlgebraic : DerivationExtendsUniquelyAlgebraic.{u, v, w, x} := by
  intro R F F' M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D
  obtain ⟨D', hD'⟩ := exists_derivation_extend_algebraic (F' := F') D
  exact ⟨D', hD', fun D'' hD'' => derivation_eq_of_compAlgebraMap_eq D'' D' (hD''.trans hD'.symm)⟩

theorem derivationEqOfEqOnTranscendenceBasis : DerivationEqOfEqOnTranscendenceBasis.{u, v, w, x, y} := by
  intro R F F' M ι _ _ _ _ _ _ _ _ _ b hb D₁ D₂ hF hbD
  let E := IntermediateField.adjoin F (Set.range b)
  have : Algebra.IsAlgebraic E F' := hb.isAlgebraic_field
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have hE : ∀ c : E, (D₁ - D₂) (algebraMap E F' c) = 0 := fun c =>
    derivation_eq_zero_of_mem_adjoin (D₁ - D₂) (fun c => by simp [hF c]) (Set.range b)
      (by rintro _ ⟨i, rfl⟩; simp [hbD i]) _ c.2
  rw [← sub_eq_zero]
  ext a
  simpa using derivation_eq_zero_of_isAlgebraic (D₁ - D₂) hE (Algebra.IsAlgebraic.isAlgebraic a)

theorem algebraicIndependentOfKaehlerLinearIndependent : AlgebraicIndependentOfKaehlerLinearIndependent.{v, w, y} := by
  intro F F' ι _ _ _ _ a hli
  classical
  refine algebraicIndependent_of_finite_type' (algebraMap F F').injective fun t _ _ i hi => ?_

  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span hli).coord i)
  let δ : Derivation F F' F' := g.compDer (KaehlerDifferential.D F F')
  have hδ : ∀ j, δ (a j) = if j = i then 1 else 0 := fun j => by
    have := congrArg (fun f => f ((Module.Basis.span hli) j)) hg
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      Module.Basis.span_apply, Module.Basis.coord_apply] at this
    show g (KaehlerDifferential.D F F' (a j)) = _
    rw [this, ← Module.Basis.span_apply hli j, Module.Basis.repr_self, Finsupp.single_apply]
  intro halg
  have halg' := IntermediateField.isAlgebraic_adjoin_iff.mpr halg
  have : CharZero (IntermediateField.adjoin F (a '' t)) :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  have hE : ∀ c : IntermediateField.adjoin F (a '' t),
      δ (algebraMap (IntermediateField.adjoin F (a '' t)) F' c) = 0 := fun c =>
    derivation_eq_zero_of_mem_adjoin δ (fun c => δ.map_algebraMap c) (a '' t)
      (by rintro _ ⟨j, hj, rfl⟩; rw [hδ, if_neg (ne_of_mem_of_not_mem hj hi)]) _ c.2
  have h1 := derivation_eq_zero_of_isAlgebraic δ hE halg'
  rw [hδ, if_pos rfl] at h1
  exact one_ne_zero h1

theorem derivationAlgebraicExtensionFacts : DerivationAlgebraicExtensionFacts.{u, v, w, x, y} :=
  ⟨derivationExtendsUniquelyAlgebraic, derivationEqOfEqOnTranscendenceBasis, algebraicIndependentOfKaehlerLinearIndependent⟩

end Foliation.Algebra
