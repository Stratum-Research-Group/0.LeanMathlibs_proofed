import Desingularization.FunctorialResolution.FormalTubes.FittingJacobian.LeibnizVanishing
universe u

open Polynomial TensorProduct

namespace Desingularization.FunctorialResolution.FormalTubes.FittingJacobian

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B}
  {A : Type u} [CommRing A] [Algebra k A] (E : EtaleCoordinateChart F A)

variable (F) in
abbrev TruncatedRing (N : ℕ) := B ⧸ Ideal.span {F.parameter ^ N}

noncomputable def truncationHom (N : ℕ) : A →+* TruncatedRing F N := (Ideal.Quotient.mk _).comp E.restriction.toRingHom

theorem truncationHom_apply (N : ℕ) (a : A) : truncationHom E N a = Ideal.Quotient.mk _ (E.restriction a) := rfl

noncomputable def derivativeVector (N : ℕ) (g : A) : Fin E.numCoords → TruncatedRing F N := fun j => truncationHom E N (E.derivation j g)

variable [Algebra k[X] B] (hX : ∀ p : k[X], algebraMap k[X] B p = aeval F.parameter p)
include hX

noncomputable def coordinateDifferential (N : ℕ) (j : Fin E.numCoords) : TruncatedRing F N ⊗[B] KaehlerDifferential k[X] B :=
  (1 : TruncatedRing F N) ⊗ₜ[B] KaehlerDifferential.D k[X] B (E.restriction (E.coord j))

omit hX in
theorem one_tmul_smul_eq (N : ℕ) (b : B) (x : KaehlerDifferential k[X] B) :
    (1 : TruncatedRing F N) ⊗ₜ[B] (b • x) = Ideal.Quotient.mk (Ideal.span {F.parameter ^ N}) b • ((1 : TruncatedRing F N) ⊗ₜ[B] x) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  congr 1

theorem kaehlerD_parameter_pow_eq_zero (N : ℕ) : KaehlerDifferential.D k[X] B (F.parameter ^ N) = 0 := by
  have h : F.parameter ^ N = algebraMap k[X] B (X ^ N) := by
    rw [hX, aeval_X_pow]
  rw [h, Derivation.map_algebraMap]

theorem one_tmul_kaehlerD_of_mem {N : ℕ} {b : B} (hb : b ∈ Ideal.span {F.parameter ^ N}) :
    (1 : TruncatedRing F N) ⊗ₜ[B] KaehlerDifferential.D k[X] B b = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  rw [Derivation.leibniz, kaehlerD_parameter_pow_eq_zero hX N, smul_zero, zero_add, one_tmul_smul_eq N,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_smul]

theorem one_tmul_kaehlerD_map (N : ℕ) (a : A) :
    (1 : TruncatedRing F N) ⊗ₜ[B] KaehlerDifferential.D k[X] B (E.restriction a) = ∑ j, truncationHom E N (E.derivation j a) • coordinateDifferential E N j := by
  classical
  let G : A →+ TruncatedRing F N ⊗[B] KaehlerDifferential k[X] B :=
    AddMonoidHom.mk' (fun a => (1 : TruncatedRing F N) ⊗ₜ[B] KaehlerDifferential.D k[X] B (E.restriction a)
        - ∑ j, truncationHom E N (E.derivation j a) • coordinateDifferential E N j)
      (by
        intro x y
        simp only [map_add, TensorProduct.tmul_add, add_smul, Finset.sum_add_distrib]
        abel)
  have hG : ∀ x, G x = (1 : TruncatedRing F N) ⊗ₜ[B] KaehlerDifferential.D k[X] B (E.restriction x)
        - ∑ j, truncationHom E N (E.derivation j x) • coordinateDifferential E N j := fun _ => rfl
  have key := eq_zero_of_leibniz_vanishing_on_coordinates E (truncationHom E N) G ?_ ?_ ?_ ?_ a
  · rw [hG] at key
    exact sub_eq_zero.mp key
  · intro x y
    simp only [hG, map_mul, Derivation.leibniz, smul_eq_mul, TensorProduct.tmul_add, one_tmul_smul_eq N,
      map_add, add_smul, mul_smul, Finset.sum_add_distrib, smul_sub, Finset.smul_sum, ← truncationHom_apply]
    abel
  · intro c
    have h1 : E.restriction (algebraMap k A c) = algebraMap k[X] B (C c) := by
      rw [AlgHom.commutes, hX, aeval_C]
    simp only [hG, h1, Derivation.map_algebraMap, map_zero, zero_smul, Finset.sum_const_zero, sub_zero,
      TensorProduct.tmul_zero]
  · have h1 : KaehlerDifferential.D k[X] B (E.restriction E.parameter) = 0 := by
      rw [E.restriction_parameter, ← pow_one F.parameter, kaehlerD_parameter_pow_eq_zero hX 1]
    simp only [hG, h1, E.derivation_parameter, map_zero, zero_smul, Finset.sum_const_zero, sub_zero,
      TensorProduct.tmul_zero]
  · intro i
    simp only [hG, E.derivation_coord, apply_ite (truncationHom E N), map_one, map_zero, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [coordinateDifferential, sub_self]

theorem derivativeVector_relation (N : ℕ) {g : A} (hg : g ∈ E.vanishingIdeal N) : ∑ j, derivativeVector E N g j • coordinateDifferential E N j = 0 := by
  have hmem : E.restriction g ∈ Ideal.span {F.parameter ^ N} := hg
  have h := one_tmul_kaehlerD_map E hX N g
  rw [one_tmul_kaehlerD_of_mem hX hmem] at h
  exact h.symm

theorem span_coordinateDifferential_eq_top (N : ℕ) : Submodule.span (TruncatedRing F N) (Set.range (coordinateDifferential E N)) = ⊤ := by
  classical
  set S := Submodule.span (TruncatedRing F N) (Set.range (coordinateDifferential E N)) with hS
  have hD : ∀ b : B, (1 : TruncatedRing F N) ⊗ₜ[B] KaehlerDifferential.D k[X] B b ∈ S := by
    intro b
    obtain ⟨a, ha⟩ := exists_sub_mem_span_pow E N b
    have hb : b = (b - E.restriction a) + E.restriction a := by ring
    rw [hb, map_add, TensorProduct.tmul_add, one_tmul_kaehlerD_of_mem hX ha, zero_add,
      one_tmul_kaehlerD_map E hX N a]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h1 : ∀ x : KaehlerDifferential k[X] B, (1 : TruncatedRing F N) ⊗ₜ[B] x ∈ S := by
    intro x
    have hx : x ∈ Submodule.span B (Set.range (KaehlerDifferential.D k[X] B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      exact hD b
    | zero => rw [TensorProduct.tmul_zero]; exact S.zero_mem
    | add y z _ _ hy hz => rw [TensorProduct.tmul_add]; exact S.add_mem hy hz
    | smul b y _ hy => rw [one_tmul_smul_eq N]; exact S.smul_mem _ hy
  rw [eq_top_iff]
  rintro z -
  induction z using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | tmul r x =>
    have : r ⊗ₜ[B] x = r • ((1 : TruncatedRing F N) ⊗ₜ[B] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]; exact S.smul_mem _ (h1 x)
  | add y z hy hz => exact S.add_mem hy hz

end Desingularization.FunctorialResolution.FormalTubes.FittingJacobian
