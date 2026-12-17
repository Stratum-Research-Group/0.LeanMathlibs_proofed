import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.JetTubes.GroupRepresentations
open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient

universe u

namespace Desingularization.FunctorialResolution.JetTubes

noncomputable section

variable {k : Type u} [Field k] {r L1 : ℕ}

abbrev ExtendedVariables (L1 r : ℕ) : Type := Fin L1 ⊕ Unit ⊕ Fin r

abbrev ExtendedFunctionField (k : Type u) [Field k] (L1 r : ℕ) : Type u := FractionRing (MvPolynomial (ExtendedVariables L1 r) k)

def yVar (l : Fin (L1 + r)) : ExtendedVariables L1 r := (finSumFinEquiv.symm l).elim Sum.inl (fun j => Sum.inr (Sum.inr j))

def tVar : ExtendedVariables L1 r := Sum.inr (Sum.inl ())

theorem yVar_castAdd (i : Fin L1) : yVar (Fin.castAdd r i) = (Sum.inl i : ExtendedVariables L1 r) := by
  simp [yVar]
theorem yVar_natAdd (j : Fin r) : yVar (Fin.natAdd L1 j) = (Sum.inr (Sum.inr j) : ExtendedVariables L1 r) := by
  simp [yVar]

abbrev extendedCoord (k : Type u) [Field k] (w : ExtendedVariables L1 r) : ExtendedFunctionField k L1 r := algebraMap (MvPolynomial (ExtendedVariables L1 r) k) _ (X w)

abbrev detPolyExtended (k : Type u) [Field k] (L1 r : ℕ) : MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r) :=
  determinant r (L1 + r) (ExtendedFunctionField k L1 r)

abbrev toFractionField (k : Type u) [Field k] (L1 r : ℕ) : MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r) →+* _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r) :=
  algebraMap _ _

abbrev constantsToFractionField (k : Type u) [Field k] (L1 r : ℕ) : ExtendedFunctionField k L1 r →+* _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r) := algebraMap _ _

theorem toFractionField_detPolyExtended_ne_zero : toFractionField k L1 r (detPolyExtended k L1 r) ≠ 0 := by
  have hinj : Function.Injective (toFractionField k L1 r) :=
    IsFractionRing.injective (MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r)) _
  exact (map_ne_zero_iff _ hinj).mpr (detPoly_ne_zero _ _)

theorem toFractionField_C (a : ExtendedFunctionField k L1 r) :
    algebraMap (MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r)) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) (C a) =
      algebraMap (ExtendedFunctionField k L1 r) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) a := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem eval_identity_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {L : ℕ} (p : MvPolynomial (Coordinate r L) R) :
    eval identityValue (map f p) = f (eval identityValue p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, map_X, eval_X, hp]
    congr 1
    cases n with
    | linear a b =>
      simp only [identityValue]
      split_ifs <;> simp
    | firstTorus => simp [identityValue]
    | secondTorus => simp [identityValue]
    | translation l => simp [identityValue]

variable (ρ : LinearRepresentationData k r (L1 + r)) (M : ℕ)

def yNumerator (l : Fin (L1 + r)) : MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r) :=
  X Coordinate.firstTorus ^ M * ∑ m, map (algebraMap k _) (ρ.matrix l m) * C (extendedCoord k (yVar m)) +
    C (extendedCoord k tVar ^ M) * X Coordinate.firstTorus ^ M * X (Coordinate.translation l) * detPolyExtended k L1 r ^ ρ.determinantExponent

def variableNumerator : ExtendedVariables L1 r → MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r)
  | .inl i => yNumerator ρ M (Fin.castAdd r i)
  | .inr (.inl _) => C (extendedCoord k tVar) * X Coordinate.firstTorus
  | .inr (.inr j) => yNumerator ρ M (Fin.natAdd L1 j)

def variableDegree : ExtendedVariables L1 r → ℕ
  | .inr (.inl _) => 0
  | _ => ρ.determinantExponent

def variableImage (w : ExtendedVariables L1 r) : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r) :=
  toFractionField k L1 r (variableNumerator ρ M w) / toFractionField k L1 r (detPolyExtended k L1 r) ^ variableDegree ρ w

theorem variableNumerator_yVar (l : Fin (L1 + r)) : variableNumerator ρ M (yVar l) = yNumerator ρ M l := by
  induction l using Fin.addCases with
  | left i => rw [yVar_castAdd]; rfl
  | right j => rw [yVar_natAdd]; rfl

theorem variableDegree_yVar (l : Fin (L1 + r)) : variableDegree ρ (yVar l) = ρ.determinantExponent := by
  induction l using Fin.addCases with
  | left i => rw [yVar_castAdd]; rfl
  | right j => rw [yVar_natAdd]; rfl

theorem variableImage_mul_detPoly_pow (w : ExtendedVariables L1 r) :
    variableImage ρ M w * toFractionField k L1 r (detPolyExtended k L1 r) ^ variableDegree ρ w = toFractionField k L1 r (variableNumerator ρ M w) := by
  unfold variableImage
  exact div_mul_cancel₀ _ (pow_ne_zero _ toFractionField_detPolyExtended_ne_zero)

theorem eval_identity_yNumerator (l : Fin (L1 + r)) : eval identityValue (yNumerator ρ M l) = extendedCoord k (yVar l) := by
  simp only [yNumerator, RingHom.map_add, map_mul, map_pow, RingHom.map_finsetSum, eval_identity_map, ρ.eval_identity]
  simp [detPolyExtended, eval_identity_detPoly, identityValue, apply_ite, ite_mul, Finset.sum_ite_eq]

theorem eval_identity_variableNumerator (w : ExtendedVariables L1 r) : eval identityValue (variableNumerator ρ M w) = extendedCoord k w := by
  rcases w with i | ⟨⟨⟩⟩ | j
  · show eval identityValue (yNumerator ρ M (Fin.castAdd r i)) = _
    rw [eval_identity_yNumerator, yVar_castAdd]
  · simp [variableNumerator, identityValue, tVar]
  · show eval identityValue (yNumerator ρ M (Fin.natAdd L1 j)) = _
    rw [eval_identity_yNumerator, yVar_natAdd]

def polynomialCoaction : MvPolynomial (ExtendedVariables L1 r) k →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r) := aeval (variableImage ρ M)

theorem polynomialCoaction_exists_numerator (a : MvPolynomial (ExtendedVariables L1 r) k) : ∃ (A : MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r)) (N : ℕ),
    polynomialCoaction ρ M a * toFractionField k L1 r (detPolyExtended k L1 r) ^ N = toFractionField k L1 r A ∧
      eval identityValue A = algebraMap _ (ExtendedFunctionField k L1 r) a := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C (algebraMap k (ExtendedFunctionField k L1 r) c), 0, ?_, ?_⟩
    · rw [pow_zero, mul_one, toFractionField_C]
      simp only [polynomialCoaction, aeval_C]
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r)),
        MvPolynomial.algebraMap_apply, toFractionField_C]
    · rw [eval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  | add p q hp hq =>
    obtain ⟨A, N, h1, h2⟩ := hp
    obtain ⟨B, N', h3, h4⟩ := hq
    refine ⟨A * detPolyExtended k L1 r ^ N' + B * detPolyExtended k L1 r ^ N, N + N', ?_, ?_⟩
    · have hadd : polynomialCoaction ρ M (p + q) = polynomialCoaction ρ M p + polynomialCoaction ρ M q :=
        (polynomialCoaction ρ M).toRingHom.map_add p q
      simp only [hadd, RingHom.map_add, map_mul, map_pow]
      rw [pow_add]
      linear_combination (toFractionField k L1 r (detPolyExtended k L1 r)) ^ N' * h1 +
        (toFractionField k L1 r (detPolyExtended k L1 r)) ^ N * h3
    · simp [h2, h4, detPolyExtended, eval_identity_detPoly]
  | mul_X p w hp =>
    obtain ⟨A, N, h1, h2⟩ := hp
    refine ⟨A * variableNumerator ρ M w, N + variableDegree ρ w, ?_, ?_⟩
    · have hX : polynomialCoaction ρ M (X w) = variableImage ρ M w := aeval_X _ _
      rw [map_mul, hX, map_mul, ← h1, ← variableImage_mul_detPoly_pow ρ M w, pow_add]
      ring
    · rw [map_mul, h2, eval_identity_variableNumerator, map_mul]

theorem polynomialCoaction_injective : Function.Injective (polynomialCoaction ρ M) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  obtain ⟨A, N, h1, h2⟩ := polynomialCoaction_exists_numerator ρ M a
  rw [ha, zero_mul] at h1
  have hinj : Function.Injective (toFractionField k L1 r) :=
    IsFractionRing.injective (MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r)) _
  have hA : A = 0 := hinj (h1.symm.trans (map_zero _).symm)
  rw [hA, map_zero] at h2
  exact IsFractionRing.injective (MvPolynomial (ExtendedVariables L1 r) k) (ExtendedFunctionField k L1 r)
    (h2.symm.trans (map_zero _).symm)

def coaction : ExtendedFunctionField k L1 r →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r) := IsFractionRing.liftAlgHom (polynomialCoaction_injective ρ M)

theorem coaction_algebraMap (a : MvPolynomial (ExtendedVariables L1 r) k) : coaction ρ M (algebraMap _ _ a) = polynomialCoaction ρ M a := by
  rw [coaction, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

theorem coaction_extendedCoord (w : ExtendedVariables L1 r) : coaction ρ M (extendedCoord k w) = variableImage ρ M w := by
  exact (coaction_algebraMap ρ M (X w)).trans (aeval_X _ _)

theorem coaction_tVar : coaction ρ M (extendedCoord k tVar) = algebraMap (ExtendedFunctionField k L1 r) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) (extendedCoord k tVar) *
    algebraMap (MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r)) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) (X Coordinate.firstTorus) := by
  rw [coaction_extendedCoord]
  simp only [variableImage, variableNumerator, variableDegree, tVar, pow_zero, div_one, map_mul]
  rw [toFractionField_C]

theorem coaction_yVar (l : Fin (L1 + r)) : coaction ρ M (extendedCoord k (yVar l)) =
    toFractionField k L1 r (X Coordinate.firstTorus) ^ M *
      ∑ m, toFractionField k L1 r (map (algebraMap k (ExtendedFunctionField k L1 r)) (ρ.matrix l m)) / toFractionField k L1 r (detPolyExtended k L1 r) ^ ρ.determinantExponent * constantsToFractionField k L1 r (extendedCoord k (yVar m)) +
    (constantsToFractionField k L1 r (extendedCoord k tVar) * toFractionField k L1 r (X Coordinate.firstTorus)) ^ M * toFractionField k L1 r (X (Coordinate.translation l)) := by
  have hD := toFractionField_detPolyExtended_ne_zero (k := k) (L1 := L1) (r := r)
  rw [coaction_extendedCoord]
  unfold variableImage
  rw [variableNumerator_yVar, variableDegree_yVar]
  simp only [yNumerator, RingHom.map_add, map_mul, map_pow, RingHom.map_finsetSum, toFractionField_C]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp
  ring

def extendedCoaction (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (hρ1 : IsRepresentation ρ1) (M : ℕ) :
    ExtendedFunctionField k L1 r →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r) :=
  coaction (extendedGammaData ρ1 hρ1 M) M

theorem extendedCoaction_tVar (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (hρ1 : IsRepresentation ρ1) (M : ℕ) :
    extendedCoaction ρ1 hρ1 M (extendedCoord k tVar) = algebraMap (ExtendedFunctionField k L1 r) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) (extendedCoord k tVar) *
      algebraMap (MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r)) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) (X Coordinate.firstTorus) := by
  exact coaction_tVar _ _

end

end Desingularization.FunctorialResolution.JetTubes
