import Desingularization.FunctorialResolution.JetTubes.ProductFractionField
open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient

universe u

namespace Desingularization.FunctorialResolution.JetTubes

noncomputable section

set_option synthInstance.maxHeartbeats 200000

variable {k : Type u} [Field k] {r L1 : ℕ} (ρ : LinearRepresentationData k r (L1 + r)) (M : ℕ)

theorem field_identity_composed_substitutions {F : Type*} [Field F] {L : ℕ} (M n : ℕ) (U1 U2 D1 D2 T t1 : F) (hD1 : D1 ≠ 0) (hD2 : D2 ≠ 0)
    (N1 N2 : Fin L → Fin L → F) (y t2 : Fin L → F) (l : Fin L) :
    (U1 ^ M * ∑ x, N1 l x * (U2 ^ M * ∑ x1, N2 x x1 / D2 ^ n * y x1 + (T * U2) ^ M * t2 x) +
        (T * U2) ^ M * U1 ^ M * t1 * D1 ^ n) * (D1 * D2) ^ n =
      ((U1 * U2) ^ M * ∑ x, (∑ c, N1 l c * N2 c x) * y x +
        T ^ M * (U1 * U2) ^ M * (t1 + ∑ m, N1 l m * t2 m / D1 ^ n) * (D1 * D2) ^ n) * D1 ^ n := by
  have hsum : ∑ x, N1 l x * (U2 ^ M * ∑ x1, N2 x x1 / D2 ^ n * y x1 + (T * U2) ^ M * t2 x) =
      U2 ^ M * (∑ x, (∑ c, N1 l c * N2 c x) * y x) / D2 ^ n + (T * U2) ^ M * ∑ m, N1 l m * t2 m := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum2 : ∑ m, N1 l m * t2 m / D1 ^ n = (∑ m, N1 l m * t2 m) / D1 ^ n := by
    rw [Finset.sum_div]
  rw [hsum, hsum2]
  have h1 : D1 ^ n ≠ 0 := pow_ne_zero _ hD1
  have h2 : D2 ^ n ≠ 0 := pow_ne_zero _ hD2
  generalize ∑ x, (∑ c, N1 l c * N2 c x) * y x = S1
  generalize ∑ m, N1 l m * t2 m = S2
  rw [mul_pow]
  field_simp
  ring

theorem coaction_extension_coordinate_numerator (l : Fin (L1 + r)) :
    extendAlongAction (coaction ρ M) (yNumerator ρ M l) * multiplicationMap ρ (detPolyExtended k L1 r) ^ ρ.determinantExponent =
      multiplicationMap ρ (yNumerator ρ M l) * extendAlongAction (coaction ρ M) (detPolyExtended k L1 r) ^ ρ.determinantExponent := by
  have hD1 : toProductFractionField r (L1 + r) (ExtendedFunctionField k L1 r)
      ((rename Sum.inl) (determinant r (L1 + r) (ExtendedFunctionField k L1 r))) ≠ 0 :=
    toProductFractionField_inl_detPoly_ne_zero
  have hD2 : toProductFractionField r (L1 + r) (ExtendedFunctionField k L1 r)
      ((rename Sum.inr) (determinant r (L1 + r) (ExtendedFunctionField k L1 r))) ≠ 0 :=
    toProductFractionField_inr_detPoly_ne_zero
  have key := field_identity_composed_substitutions M ρ.determinantExponent
    (toProductFractionField r (L1 + r) (ExtendedFunctionField k L1 r) (X (Sum.inl Coordinate.firstTorus)))
    (toProductFractionField r (L1 + r) (ExtendedFunctionField k L1 r) (X (Sum.inr Coordinate.firstTorus)))
    _ _
    (algebraMap (ExtendedFunctionField k L1 r) (ProductFunctionField r (L1 + r) (ExtendedFunctionField k L1 r))
      (extendedCoord k tVar))
    (toProductFractionField r (L1 + r) (ExtendedFunctionField k L1 r) (X (Sum.inl (Coordinate.translation l))))
    hD1 hD2
    (fun a b => toProductFractionField r (L1 + r) (ExtendedFunctionField k L1 r)
      ((rename Sum.inl) ((map (algebraMap k (ExtendedFunctionField k L1 r))) (ρ.matrix a b))))
    (fun a b => toProductFractionField r (L1 + r) (ExtendedFunctionField k L1 r)
      ((rename Sum.inr) ((map (algebraMap k (ExtendedFunctionField k L1 r))) (ρ.matrix a b))))
    (fun x => algebraMap (ExtendedFunctionField k L1 r) (ProductFunctionField r (L1 + r) (ExtendedFunctionField k L1 r))
      (extendedCoord k (yVar x)))
    (fun m => toProductFractionField r (L1 + r) (ExtendedFunctionField k L1 r) (X (Sum.inr (Coordinate.translation m))))
    l
  beta_reduce at key
  simp only [yNumerator.eq_1, map_add, map_mul, map_pow, map_sum, map_div₀, extendCoaction_C, extendCoaction_X,
    extendCoaction_map, extendCoaction_detPoly, comultiplicationFraction_C, comultiplicationFraction_u,
    comultiplicationFraction_t, comultiplicationFraction_N, comultiplicationFraction_detPoly, coaction_yVar,
    coaction_tVar, toRightFactor_algebraMap, toRightFactor_algebraMap_polynomial, rename_X]
  exact key

theorem coaction_extension_weighted_numerator (w : ExtendedVariables L1 r) :
    extendAlongAction (coaction ρ M) (variableNumerator ρ M w) * multiplicationMap ρ (detPolyExtended k L1 r) ^ variableDegree ρ w =
      multiplicationMap ρ (variableNumerator ρ M w) * extendAlongAction (coaction ρ M) (detPolyExtended k L1 r) ^ variableDegree ρ w := by
  rcases w with i | ⟨⟨⟩⟩ | j
  · rw [← yVar_castAdd, variableNumerator_yVar, variableDegree_yVar]
    exact coaction_extension_coordinate_numerator ρ M _
  · rw [variableNumerator.eq_2, variableDegree.eq_1]
    simp only [pow_zero, mul_one, map_mul, extendCoaction_C, extendCoaction_X, comultiplicationFraction_C,
      comultiplicationFraction_u]
    rw [coaction_tVar]
    simp only [map_mul, toRightFactor_algebraMap, toRightFactor_algebraMap_polynomial, rename_X]
    ring
  · rw [← yVar_natAdd, variableNumerator_yVar, variableDegree_yVar]
    exact coaction_extension_coordinate_numerator ρ M _

private theorem mul_pow_clear_add {R : Type*} [CommRing R] {a b x y s : R} {N N' : ℕ}
    (hA : a * s ^ N = x) (hB : b * s ^ N' = y) : (a + b) * s ^ (N + N') = x * s ^ N' + y * s ^ N := by
  linear_combination s ^ N' * hA + s ^ N * hB

private theorem mul_pow_clear_mul {R : Type*} [CommRing R] {a b x y s : R} {N D : ℕ}
    (hA : a * s ^ N = x) (hB : b * s ^ D = y) : a * b * s ^ (N + D) = x * y := by
  linear_combination b * s ^ D * hA + x * hB

private theorem cross_pow_add {R : Type*} [CommRing R] {a a' b b' s u : R} {N N' : ℕ}
    (hA : a * s ^ N = a' * u ^ N) (hB : b * s ^ N' = b' * u ^ N') :
    (a * u ^ N' + b * u ^ N) * s ^ (N + N') = (a' * s ^ N' + b' * s ^ N) * u ^ (N + N') := by
  linear_combination u ^ N' * s ^ N' * hA + u ^ N * s ^ N * hB

private theorem cross_pow_mul {R : Type*} [CommRing R] {a a' b b' s u : R} {N D : ℕ}
    (hA : a * s ^ N = a' * u ^ N) (hB : b * s ^ D = b' * u ^ D) :
    a * b * s ^ (N + D) = a' * b' * u ^ (N + D) := by
  linear_combination b * s ^ D * hA + a' * u ^ N * hB

theorem exists_coaction_extension_clearing_denominator (a : MvPolynomial (ExtendedVariables L1 r) k) : ∃ (A : MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r)) (N : ℕ),
    polynomialCoaction ρ M a * toFractionField k L1 r (detPolyExtended k L1 r) ^ N = toFractionField k L1 r A ∧
      extendAlongAction (coaction ρ M) A * multiplicationMap ρ (detPolyExtended k L1 r) ^ N = multiplicationMap ρ A * extendAlongAction (coaction ρ M) (detPolyExtended k L1 r) ^ N := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C (algebraMap k (ExtendedFunctionField k L1 r) c), 0, ?_, ?_⟩
    · rw [pow_zero, mul_one, toFractionField_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply]
    · rw [pow_zero, pow_zero, mul_one, mul_one, extendCoaction_C, comultiplicationFraction_C, AlgHom.commutes,
        IsScalarTower.algebraMap_apply k (ExtendedFunctionField k L1 r), toRightFactor_algebraMap]
  | add p q hp hq =>
    obtain ⟨A, N, hA1, hA2⟩ := hp
    obtain ⟨B, N', hB1, hB2⟩ := hq
    refine ⟨A * detPolyExtended k L1 r ^ N' + B * detPolyExtended k L1 r ^ N, N + N', ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow]
      exact mul_pow_clear_add hA1 hB1
    · simp only [map_add, map_mul, map_pow]
      exact cross_pow_add hA2 hB2
  | mul_X p w hp =>
    obtain ⟨A, N, hA1, hA2⟩ := hp
    have hv := variableImage_mul_detPoly_pow ρ M w
    have h3 := coaction_extension_weighted_numerator ρ M w
    refine ⟨A * variableNumerator ρ M w, N + variableDegree ρ w, ?_, ?_⟩
    · rw [map_mul, map_mul, polynomialCoaction.eq_1, aeval_X]
      rw [polynomialCoaction.eq_1] at hA1
      exact mul_pow_clear_mul hA1 hv
    · rw [map_mul, map_mul]
      exact cross_pow_mul hA2 h3

private theorem mul_pow_cross_clear {R : Type*} [CommRing R] {a b x y p q s : R} {N N' : ℕ}
    (hA : a * s ^ N = x) (hB : b * s ^ N' = y) (hpq : a * q = b * p) :
    x * s ^ N' * q = y * s ^ N * p := by
  linear_combination (-(s ^ N' * q)) * hA + (s ^ N * p) * hB + (s ^ N * s ^ N') * hpq

private theorem cross_pow_cancel {R : Type*} [CommRing R] [IsDomain R] {eA eB eP eQ mA mB mP mQ e m : R} {N N' : ℕ}
    (hi : eA * e ^ N' * eQ = eB * e ^ N * eP) (hii : mA * m ^ N' * mQ = mB * m ^ N * mP)
    (hA : eA * m ^ N = mA * e ^ N) (hB : eB * m ^ N' = mB * e ^ N')
    (hc : eB * e ^ N * mB * m ^ N ≠ 0) : eP * mQ = mP * eQ := by
  have key : (eB * e ^ N * mB * m ^ N) * (eP * mQ - mP * eQ) = 0 := by
    linear_combination (-(mB * m ^ N * mQ)) * hi + (eB * e ^ N * eQ) * hii +
      (eQ * mQ * e ^ N' * mB) * hA - (eQ * mQ * mA * e ^ N) * hB
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hc)

theorem isAction_groupCoaction : IsRationalAction ρ (coaction ρ M) := by
  have hd : toFractionField k L1 r (detPolyExtended k L1 r) ≠ 0 := toFractionField_detPolyExtended_ne_zero
  have he : extendAlongAction (coaction ρ M) (detPolyExtended k L1 r) ≠ 0 := by
    rw [extendCoaction_detPoly]
    exact toProductFractionField_inl_detPoly_ne_zero
  have hm : multiplicationMap ρ (detPolyExtended k L1 r) ≠ 0 := by
    rw [comultiplicationFraction_detPoly]
    exact mul_ne_zero toProductFractionField_inl_detPoly_ne_zero toProductFractionField_inr_detPoly_ne_zero
  have hpc : ∀ b : MvPolynomial (ExtendedVariables L1 r) k, b ≠ 0 → polynomialCoaction ρ M b ≠ 0 :=
    fun b hb => (map_ne_zero_iff _ (polynomialCoaction_injective ρ M)).mpr hb
  have hf : ∀ f : ExtendedFunctionField k L1 r, ∃ a b : MvPolynomial (ExtendedVariables L1 r) k, b ≠ 0 ∧
      f = algebraMap _ (ExtendedFunctionField k L1 r) a / algebraMap _ (ExtendedFunctionField k L1 r) b := by
    intro f
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ExtendedVariables L1 r) k) f
    exact ⟨a, b, nonZeroDivisors.ne_zero hb, rfl⟩
  refine ⟨fun f => ?_, fun f P Q _ hPQ => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := hf f
    obtain ⟨A, N, hA1, hA2⟩ := polynomialCoaction_exists_numerator ρ M a
    obtain ⟨B, N', hB1, hB2⟩ := polynomialCoaction_exists_numerator ρ M b
    have hbK : algebraMap (MvPolynomial (ExtendedVariables L1 r) k) (ExtendedFunctionField k L1 r) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb
    have hD1 : eval identityValue (detPolyExtended k L1 r) = 1 := eval_identity_detPoly _ _
    refine ⟨A * detPolyExtended k L1 r ^ N', B * detPolyExtended k L1 r ^ N, ?_, ?_, ?_⟩
    · rw [map_mul, map_pow, hD1, one_pow, mul_one, hB2]
      exact hbK
    · rw [map_div₀, coaction_algebraMap, coaction_algebraMap, map_mul, map_mul, map_pow, map_pow, ← hA1, ← hB1]
      have := hpc b hb
      field_simp
    · rw [map_mul, map_mul, map_pow, map_pow, hD1, one_pow, one_pow, mul_one, mul_one, hA2, hB2,
        div_mul_cancel₀ _ hbK]
  · obtain ⟨a, b, hb, rfl⟩ := hf f
    obtain ⟨A, N, hA1, hA2⟩ := exists_coaction_extension_clearing_denominator ρ M a
    obtain ⟨B, N', hB1, hB2⟩ := exists_coaction_extension_clearing_denominator ρ M b
    rw [map_div₀, coaction_algebraMap, coaction_algebraMap] at hPQ
    have hpb := hpc b hb
    have hPQ' : polynomialCoaction ρ M a * toFractionField k L1 r Q =
        polynomialCoaction ρ M b * toFractionField k L1 r P := by
      rw [← hPQ]
      field_simp
    have hB0 : B ≠ 0 := by
      rintro rfl
      rw [map_zero] at hB1
      exact mul_ne_zero hpb (pow_ne_zero _ hd) hB1
    have hMB : multiplicationMap ρ B ≠ 0 :=
      (map_ne_zero_iff _ (comultiplicationFraction_injective ρ)).mpr hB0
    have hEB : extendAlongAction (coaction ρ M) B ≠ 0 := by
      intro h
      rw [h, zero_mul] at hB2
      exact mul_ne_zero hMB (pow_ne_zero _ he) hB2.symm
    have hpoly : A * detPolyExtended k L1 r ^ N' * Q = B * detPolyExtended k L1 r ^ N * P := by
      apply IsFractionRing.injective (MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r))
        (VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r))
      change toFractionField k L1 r (A * detPolyExtended k L1 r ^ N' * Q) =
        toFractionField k L1 r (B * detPolyExtended k L1 r ^ N * P)
      simp only [map_mul, map_pow]
      exact mul_pow_cross_clear hA1 hB1 hPQ'
    have hi := congrArg (extendAlongAction (coaction ρ M)) hpoly
    have hii := congrArg (multiplicationMap ρ) hpoly
    simp only [map_mul, map_pow] at hi hii
    have hc : extendAlongAction (coaction ρ M) B * extendAlongAction (coaction ρ M) (detPolyExtended k L1 r) ^ N *
        multiplicationMap ρ B * multiplicationMap ρ (detPolyExtended k L1 r) ^ N ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hEB (pow_ne_zero _ he)) hMB) (pow_ne_zero _ hm)
    exact cross_pow_cancel hi hii hA2 hB2 hc

theorem isAction_ambientCoaction (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (hρ1 : IsRepresentation ρ1) (M' : ℕ) :
    IsRationalAction (extendedGammaData ρ1 hρ1 M') (extendedCoaction ρ1 hρ1 M') := by
  unfold extendedCoaction
  exact isAction_groupCoaction (extendedGammaData ρ1 hρ1 M') M'

end

end Desingularization.FunctorialResolution.JetTubes
