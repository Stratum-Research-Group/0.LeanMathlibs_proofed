import Desingularization.FunctorialResolution.FormalTubes.FittingJacobian.TruncatedDerivatives
universe u

open Polynomial TensorProduct

namespace Desingularization.FunctorialResolution.FormalTubes.FittingJacobian

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B}
  {A : Type u} [CommRing A] [Algebra k A] (E : EtaleCoordinateChart F A)

noncomputable def derivativeRows (N : ℕ) : Set (Fin E.numCoords → TruncatedRing F N) := derivativeVector E N '' (E.vanishingIdeal N : Set A)

abbrev RelationQuotient (N : ℕ) := (Fin E.numCoords → TruncatedRing F N) ⧸ Submodule.span (TruncatedRing F N) (derivativeRows E N)

theorem derivativeVector_add (N : ℕ) (a a' : A) : derivativeVector E N (a + a') = derivativeVector E N a + derivativeVector E N a' := by
  funext j
  simp only [derivativeVector, map_add, Pi.add_apply]

theorem derivativeVector_sub (N : ℕ) (a a' : A) : derivativeVector E N (a - a') = derivativeVector E N a - derivativeVector E N a' := by
  funext j
  simp only [derivativeVector, map_sub, Pi.sub_apply]

theorem derivativeVector_mul (N : ℕ) (a a' : A) :
    derivativeVector E N (a * a') = truncationHom E N a • derivativeVector E N a' + truncationHom E N a' • derivativeVector E N a := by
  funext j
  simp only [derivativeVector, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Pi.add_apply, Pi.smul_apply]

noncomputable def chosenPreimage (N : ℕ) (b : B) : A := (exists_sub_mem_span_pow E N b).choose

noncomputable def liftedDerivationFun (N : ℕ) (b : B) : RelationQuotient E N := Submodule.Quotient.mk (derivativeVector E N (chosenPreimage E N b))

theorem liftedDerivationFun_eq {N : ℕ} {b : B} {a : A} (h : b - E.restriction a ∈ Ideal.span {F.parameter ^ N}) :
    liftedDerivationFun E N b = Submodule.Quotient.mk (derivativeVector E N a) := by
  have hc : b - E.restriction (chosenPreimage E N b) ∈ Ideal.span {F.parameter ^ N} :=
    (exists_sub_mem_span_pow E N b).choose_spec
  unfold liftedDerivationFun
  rw [Submodule.Quotient.eq, ← derivativeVector_sub]
  apply Submodule.subset_span
  refine ⟨chosenPreimage E N b - a, ?_, rfl⟩
  show E.restriction (chosenPreimage E N b - a) ∈ Ideal.span {F.parameter ^ N}
  have hd := sub_mem h hc
  rw [map_sub]
  convert hd using 1
  ring

theorem quotient_mk_eq_truncationHom {N : ℕ} {b : B} {a : A} (h : b - E.restriction a ∈ Ideal.span {F.parameter ^ N}) :
    Ideal.Quotient.mk (Ideal.span {F.parameter ^ N}) b = truncationHom E N a := by
  rw [truncationHom_apply, Ideal.Quotient.eq]
  exact h

variable [Algebra k[X] B]

noncomputable def liftedDerivationLinear (hX : ∀ p : k[X], algebraMap k[X] B p = aeval F.parameter p) (N : ℕ) : B →ₗ[k[X]] RelationQuotient E N where
  toFun := liftedDerivationFun E N
  map_add' b1 b2 := by
    obtain ⟨a1, h1⟩ := exists_sub_mem_span_pow E N b1
    obtain ⟨a2, h2⟩ := exists_sub_mem_span_pow E N b2
    have h3 : b1 + b2 - E.restriction (a1 + a2) ∈ Ideal.span {F.parameter ^ N} := by
      rw [map_add, show b1 + b2 - (E.restriction a1 + E.restriction a2) = (b1 - E.restriction a1) + (b2 - E.restriction a2) by ring]
      exact add_mem h1 h2
    rw [liftedDerivationFun_eq E h1, liftedDerivationFun_eq E h2, liftedDerivationFun_eq E h3, derivativeVector_add, Submodule.Quotient.mk_add]
  map_smul' p b := by
    obtain ⟨a, h⟩ := exists_sub_mem_span_pow E N b
    have hp : E.restriction (aeval E.parameter p) = algebraMap k[X] B p := by
      rw [hX, ← E.restriction_parameter, Polynomial.aeval_algHom_apply]
    have h3 : p • b - E.restriction (aeval E.parameter p * a) ∈ Ideal.span {F.parameter ^ N} := by
      rw [map_mul, hp, Algebra.smul_def, ← mul_sub]
      exact Ideal.mul_mem_left _ _ h
    have h0 : derivativeVector E N (aeval E.parameter p) = 0 := by
      funext j; simp [derivativeVector, Derivation.map_aeval, E.derivation_parameter]
    rw [RingHom.id_apply, liftedDerivationFun_eq E h, liftedDerivationFun_eq E h3, derivativeVector_mul, h0, smul_zero, add_zero,
      ← Submodule.Quotient.mk_smul, truncationHom_apply, hp, Ideal.Quotient.mk_algebraMap, algebraMap_smul]

theorem liftedDerivationLinear_leibniz (hX : ∀ p : k[X], algebraMap k[X] B p = aeval F.parameter p) (N : ℕ) (b1 b2 : B) :
    liftedDerivationLinear E hX N (b1 * b2) = b1 • liftedDerivationLinear E hX N b2 + b2 • liftedDerivationLinear E hX N b1 := by
  obtain ⟨a1, h1⟩ := exists_sub_mem_span_pow E N b1
  obtain ⟨a2, h2⟩ := exists_sub_mem_span_pow E N b2
  have h12 : b1 * b2 - E.restriction (a1 * a2) ∈ Ideal.span {F.parameter ^ N} := by
    rw [map_mul, show b1 * b2 - E.restriction a1 * E.restriction a2
      = b1 * (b2 - E.restriction a2) + E.restriction a2 * (b1 - E.restriction a1) by ring]
    exact add_mem (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ h1)
  have hs : ∀ (b : B) (v : Fin E.numCoords → TruncatedRing F N),
      b • v = Ideal.Quotient.mk (Ideal.span {F.parameter ^ N}) b • v := fun b v => by
    rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
  show liftedDerivationFun E N (b1 * b2) = b1 • liftedDerivationFun E N b2 + b2 • liftedDerivationFun E N b1
  rw [liftedDerivationFun_eq E h12, liftedDerivationFun_eq E h1, liftedDerivationFun_eq E h2,
    derivativeVector_mul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add, hs b1, hs b2, quotient_mk_eq_truncationHom E h1,
    quotient_mk_eq_truncationHom E h2]

noncomputable def liftedDerivation (hX : ∀ p : k[X], algebraMap k[X] B p = aeval F.parameter p) (N : ℕ) : Derivation k[X] B (RelationQuotient E N) :=
  Derivation.mk' (liftedDerivationLinear E hX N) (liftedDerivationLinear_leibniz E hX N)

noncomputable def relationMap (hX : ∀ p : k[X], algebraMap k[X] B p = aeval F.parameter p) (N : ℕ) : TruncatedRing F N ⊗[B] KaehlerDifferential k[X] B →ₗ[TruncatedRing F N] RelationQuotient E N :=
  (liftedDerivation E hX N).liftKaehlerDifferential.liftBaseChange (TruncatedRing F N)

theorem relationMap_coordinateDifferential (hX : ∀ p : k[X], algebraMap k[X] B p = aeval F.parameter p) (N : ℕ) (i : Fin E.numCoords) :
    relationMap E hX N (coordinateDifferential E N i) = Submodule.Quotient.mk (Pi.single i 1) := by
  have hself : E.restriction (E.coord i) - E.restriction (E.coord i) ∈ Ideal.span {F.parameter ^ N} := by
    rw [sub_self]
    exact zero_mem _
  rw [relationMap, coordinateDifferential, LinearMap.liftBaseChange_tmul, one_smul,
    Derivation.liftKaehlerDifferential_comp_D]
  show liftedDerivationFun E N (E.restriction (E.coord i)) = _
  rw [liftedDerivationFun_eq E hself]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | hji
  · simp [derivativeVector, E.derivation_coord]
  · simp [derivativeVector, E.derivation_coord, hji, Ne.symm hji]

theorem relation_mem_span_derivativeRows (hX : ∀ p : k[X], algebraMap k[X] B p = aeval F.parameter p) (N : ℕ) (r : Fin E.numCoords → TruncatedRing F N) (hr : ∑ i, r i • coordinateDifferential E N i = 0) :
    r ∈ Submodule.span (TruncatedRing F N) (derivativeRows E N) := by
  have h := congrArg (relationMap E hX N) hr
  simp only [map_zero, map_sum, LinearMap.map_smul, relationMap_coordinateDifferential] at h
  have hsum : ∑ i, r i • (Pi.single i 1 : Fin E.numCoords → TruncatedRing F N) = r := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hq : (Submodule.Quotient.mk r : RelationQuotient E N)
      = ∑ i, r i • (Submodule.Quotient.mk (Pi.single i 1) : RelationQuotient E N) := by
    conv_lhs => rw [← hsum]
    rw [← Submodule.mkQ_apply, map_sum]
    simp only [map_smul, Submodule.mkQ_apply]
  rw [← Submodule.Quotient.mk_eq_zero, hq]
  exact h

end Desingularization.FunctorialResolution.FormalTubes.FittingJacobian
