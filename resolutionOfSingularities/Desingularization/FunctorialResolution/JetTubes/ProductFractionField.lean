import Desingularization.FunctorialResolution.JetTubes.ExtendedCoaction
open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient

universe u

namespace Desingularization.FunctorialResolution.JetTubes

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

abbrev toProductFractionField (r L : ℕ) (K : Type u) [Field K] : MvPolynomial (Coordinate r L ⊕ Coordinate r L) K →+* ProductFunctionField r L K := algebraMap _ _

theorem toProductFractionField_C (a : K) : toProductFractionField r L K (C a) = algebraMap K (ProductFunctionField r L K) a := by
  rw [toProductFractionField, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem algebraMap_fractionField_C (a : K) : algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (C a) = algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) a := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem detPoly_eq_rename (L : ℕ) (R : Type*) [CommRing R] : determinant r L R = rename (embedVariables r L) (determinant r 0 R) := by
  simp only [determinant, map_mul, rename_X, AlgHom.map_det]
  congr 3
  ext a b
  simp [embedVariables]

theorem detPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : map f (determinant r L R) = determinant r L S := by
  simp only [determinant, map_mul, map_X, RingHom.map_det]
  congr 3
  ext a b
  simp

theorem detPoly_vars_ne_t (x : Coordinate r L) (hx : x ∈ (determinant r L k).vars) (i : Fin L) : x ≠ Coordinate.translation i := by
  rw [detPoly_eq_rename] at hx
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hx)
  exact embedVariables_ne_t y i

theorem toProductFractionField_inl_detPoly_ne_zero : toProductFractionField r L K (rename Sum.inl (determinant r L K)) ≠ 0 := by
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    ((map_ne_zero_iff _ (rename_injective _ Sum.inl_injective)).mpr (detPoly_ne_zero L K))

theorem toProductFractionField_inr_detPoly_ne_zero : toProductFractionField r L K (rename Sum.inr (determinant r L K)) ≠ 0 := by
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    ((map_ne_zero_iff _ (rename_injective _ Sum.inr_injective)).mpr (detPoly_ne_zero L K))

theorem comultiplicationFraction_C (ρ : LinearRepresentationData k r L) (a : K) : multiplicationMap ρ (C a) = algebraMap K (ProductFunctionField r L K) a := by
  simp only [multiplicationMap, eval₂Hom_C]

theorem comultiplicationFraction_u (ρ : LinearRepresentationData k r L) :
    multiplicationMap (K := K) ρ (X Coordinate.firstTorus) = toProductFractionField r L K (X (Sum.inl Coordinate.firstTorus)) * toProductFractionField r L K (X (Sum.inr Coordinate.firstTorus)) := by
  simp only [multiplicationMap, eval₂Hom_X', map_mul]

theorem comultiplicationFraction_t (ρ : LinearRepresentationData k r L) (l : Fin L) : multiplicationMap (K := K) ρ (X (Coordinate.translation l)) = toProductFractionField r L K (X (Sum.inl (Coordinate.translation l))) +
    ∑ m, toProductFractionField r L K (rename Sum.inl (map (algebraMap k K) (ρ.matrix l m))) * toProductFractionField r L K (X (Sum.inr (Coordinate.translation m))) /
      toProductFractionField r L K (rename Sum.inl (determinant r L K)) ^ ρ.determinantExponent := by
  simp only [multiplicationMap, eval₂Hom_X']

private theorem multiplicationMap_X_of_ne (ρ : LinearRepresentationData k r L) (x : Coordinate r L)
    (hx : ∀ i, x ≠ Coordinate.translation i) :
    multiplicationMap (K := K) ρ (X x) = toProductFractionField r L K (comultiplication r L K (X x)) := by
  cases x with
  | linear a b => simp only [multiplicationMap, eval₂Hom_X', comultiplication, aeval_X]
  | firstTorus => simp only [multiplicationMap, eval₂Hom_X', comultiplication, aeval_X]
  | secondTorus => simp only [multiplicationMap, eval₂Hom_X', comultiplication, aeval_X]
  | translation l => exact absurd rfl (hx l)

private theorem map_comultiplication_X (x : Coordinate r L) :
    map (algebraMap k K) (comultiplication r L k (X x)) = comultiplication r L K (X x) := by
  cases x <;> simp [comultiplication, aeval_X, map_sum]

theorem comultiplicationFraction_map (ρ : LinearRepresentationData k r L) (p : MvPolynomial (Coordinate r L) k) (hp : ∀ x ∈ p.vars, ∀ i, x ≠ Coordinate.translation i) :
    multiplicationMap (K := K) ρ (map (algebraMap k K) p) = toProductFractionField r L K (map (algebraMap k K) (comultiplication r L k p)) := by
  have hC : ((multiplicationMap (K := K) ρ).comp (map (algebraMap k K))).comp C =
      ((toProductFractionField r L K).comp
        ((map (algebraMap k K)).comp (comultiplication r L k).toRingHom)).comp C := by
    ext a
    simp [comultiplicationFraction_C, toProductFractionField_C]
  have h := hom_congr_vars hC (p₁ := p) (p₂ := p) (fun x hx _ => by
    simp only [RingHom.comp_apply, map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [multiplicationMap_X_of_ne ρ x (hp x hx), map_comultiplication_X]) rfl
  simpa using h

theorem comultiplicationFraction_detPoly (ρ : LinearRepresentationData k r L) : multiplicationMap (K := K) ρ (determinant r L K) =
    toProductFractionField r L K (rename Sum.inl (determinant r L K)) * toProductFractionField r L K (rename Sum.inr (determinant r L K)) := by
  have hC : (multiplicationMap (K := K) ρ).comp C =
      ((toProductFractionField r L K).comp (comultiplication r L K).toRingHom).comp C := by
    ext a
    simp [comultiplicationFraction_C, toProductFractionField_C]
  have h := hom_congr_vars hC (p₁ := determinant r L K) (p₂ := determinant r L K) (fun x hx _ => by
    rw [multiplicationMap_X_of_ne ρ x (detPoly_vars_ne_t x hx)]; rfl) rfl
  rw [h]
  simp [comultiplication_detPoly]

theorem comultiplicationFraction_N (ρ : LinearRepresentationData k r L) (l m : Fin L) : multiplicationMap (K := K) ρ (map (algebraMap k K) (ρ.matrix l m)) =
    ∑ c, toProductFractionField r L K (rename Sum.inl (map (algebraMap k K) (ρ.matrix l c))) *
      toProductFractionField r L K (rename Sum.inr (map (algebraMap k K) (ρ.matrix c m))) := by
  rw [comultiplicationFraction_map ρ _ (ρ.vars_ne_translation l m), ρ.comultiplication_eq]
  simp only [map_sum, map_mul, map_rename]

def evalRight (r L : ℕ) (K : Type u) [Field K] : MvPolynomial (Coordinate r L ⊕ Coordinate r L) K →ₐ[K] MvPolynomial (Coordinate r L) K :=
  aeval (Sum.elim X (fun x => C (identityValue x)))

theorem evalRight_rename_inl (p : MvPolynomial (Coordinate r L) K) : evalRight r L K (rename Sum.inl p) = p := by
  rw [evalRight, aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply]

def coordinateNumerator (ρ : LinearRepresentationData k r L) (K : Type u) [Field K] [Algebra k K] : Coordinate r L → MvPolynomial (Coordinate r L ⊕ Coordinate r L) K
  | .linear a b => ∑ c, X (Sum.inl (Coordinate.linear a c)) * X (Sum.inr (Coordinate.linear c b))
  | .firstTorus => X (Sum.inl Coordinate.firstTorus) * X (Sum.inr Coordinate.firstTorus)
  | .secondTorus => X (Sum.inl Coordinate.secondTorus) * X (Sum.inr Coordinate.secondTorus)
  | .translation l => X (Sum.inl (Coordinate.translation l)) * rename Sum.inl (determinant r L K) ^ ρ.determinantExponent +
      ∑ m, rename Sum.inl (map (algebraMap k K) (ρ.matrix l m)) * X (Sum.inr (Coordinate.translation m))

def coordinateDegree (ρ : LinearRepresentationData k r L) : Coordinate r L → ℕ
  | .translation _ => ρ.determinantExponent
  | _ => 0

private theorem evalRight_X_inl (x : Coordinate r L) : evalRight r L K (X (Sum.inl x)) = X x := by
  simp [evalRight, aeval_X]

private theorem evalRight_X_inr (x : Coordinate r L) : evalRight r L K (X (Sum.inr x)) = C (identityValue x) := by
  simp [evalRight, aeval_X]

theorem comultiplicationFraction_coordinateNumerator (ρ : LinearRepresentationData k r L) (x : Coordinate r L) :
    multiplicationMap (K := K) ρ (X x) * toProductFractionField r L K (rename Sum.inl (determinant r L K)) ^ coordinateDegree ρ x = toProductFractionField r L K (coordinateNumerator ρ K x) := by
  have hD := toProductFractionField_inl_detPoly_ne_zero (r := r) (L := L) (K := K)
  cases x with
  | linear a b =>
    simp only [coordinateDegree, pow_zero, mul_one, multiplicationMap, eval₂Hom_X', coordinateNumerator]
  | firstTorus =>
    simp only [coordinateDegree, pow_zero, mul_one, multiplicationMap, eval₂Hom_X', coordinateNumerator]
  | secondTorus =>
    simp only [coordinateDegree, pow_zero, mul_one, multiplicationMap, eval₂Hom_X', coordinateNumerator]
  | translation l =>
    rw [comultiplicationFraction_t]
    simp only [coordinateDegree, coordinateNumerator, map_add, map_mul, map_pow, map_sum, add_mul,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hD)]

theorem evalRight_coordinateNumerator (ρ : LinearRepresentationData k r L) (x : Coordinate r L) : evalRight r L K (coordinateNumerator ρ K x) = X x * determinant r L K ^ coordinateDegree ρ x := by
  cases x with
  | linear a b =>
    simp [coordinateNumerator, coordinateDegree, evalRight_X_inl, evalRight_X_inr, identityValue]
  | firstTorus =>
    simp [coordinateNumerator, coordinateDegree, evalRight_X_inl, evalRight_X_inr, identityValue]
  | secondTorus =>
    simp [coordinateNumerator, coordinateDegree, evalRight_X_inl, evalRight_X_inr, identityValue]
  | translation l =>
    simp [coordinateNumerator, coordinateDegree, evalRight_X_inl, evalRight_X_inr, identityValue,
      evalRight_rename_inl]

theorem comultiplicationFraction_exists_numerator (ρ : LinearRepresentationData k r L) (P : MvPolynomial (Coordinate r L) K) :
    ∃ (F : MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (N : ℕ),
      multiplicationMap ρ P * toProductFractionField r L K (rename Sum.inl (determinant r L K)) ^ N = toProductFractionField r L K F ∧ evalRight r L K F = P * determinant r L K ^ N := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨C a, 0, by simp [comultiplicationFraction_C, toProductFractionField_C], by simp [evalRight]⟩
  | add P Q hP hQ =>
    obtain ⟨F₁, N₁, h₁, e₁⟩ := hP
    obtain ⟨F₂, N₂, h₂, e₂⟩ := hQ
    refine ⟨F₁ * rename Sum.inl (determinant r L K) ^ N₂ + F₂ * rename Sum.inl (determinant r L K) ^ N₁,
      N₁ + N₂, ?_, ?_⟩
    · rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← h₁, ← h₂]
      ring
    · simp only [map_add, map_mul, map_pow, evalRight_rename_inl, e₁, e₂]
      ring
  | mul_X P x hP =>
    obtain ⟨F, N, h, e⟩ := hP
    refine ⟨F * coordinateNumerator ρ K x, N + coordinateDegree ρ x, ?_, ?_⟩
    · rw [map_mul, map_mul, ← h, ← comultiplicationFraction_coordinateNumerator]
      ring
    · rw [map_mul, e, evalRight_coordinateNumerator]
      ring

theorem comultiplicationFraction_injective (ρ : LinearRepresentationData k r L) : Function.Injective (multiplicationMap (K := K) ρ) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  obtain ⟨F, N, h, e⟩ := comultiplicationFraction_exists_numerator ρ P
  rw [hP, zero_mul] at h
  have hF : F = 0 := IsFractionRing.injective _ (ProductFunctionField r L K) (h.symm.trans (map_zero _).symm)
  rw [hF, map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ (detPoly_ne_zero L K))

def comultiplicationOnFractions (ρ : LinearRepresentationData k r L) : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K →+* ProductFunctionField r L K := IsFractionRing.lift (comultiplicationFraction_injective (K := K) ρ)

theorem comultiplicationOnFractions_algebraMap (ρ : LinearRepresentationData k r L) (P : MvPolynomial (Coordinate r L) K) :
    comultiplicationOnFractions ρ (algebraMap _ (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P) = multiplicationMap ρ P := by
  exact IsFractionRing.lift_algebraMap (comultiplicationFraction_injective ρ) P

theorem toRightFactor_algebraMap_polynomial (p : MvPolynomial (Coordinate r L) K) :
    toSecondFactor r L K (algebraMap _ (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) p) = toProductFractionField r L K (rename Sum.inr p) := by
  simp only [toSecondFactor, IsFractionRing.map, IsLocalization.map_eq]
  rfl

theorem toRightFactor_algebraMap (a : K) : toSecondFactor r L K (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) a) = algebraMap K (ProductFunctionField r L K) a := by
  rw [← algebraMap_fractionField_C, toRightFactor_algebraMap_polynomial, rename_C, toProductFractionField_C]

theorem extendCoaction_C (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (a : K) : extendAlongAction α (C a) = toSecondFactor r L K (α a) := by
  simp only [extendAlongAction, eval₂Hom_C, RingHom.comp_apply]
  rfl

theorem extendCoaction_X (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (x : Coordinate r L) : extendAlongAction α (X x) = toProductFractionField r L K (X (Sum.inl x)) := by
  simp only [extendAlongAction, eval₂Hom_X']

theorem extendCoaction_map (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (p : MvPolynomial (Coordinate r L) k) :
    extendAlongAction α (map (algebraMap k K) p) = toProductFractionField r L K (rename Sum.inl (map (algebraMap k K) p)) := by
  have h : (extendAlongAction α).comp (map (algebraMap k K)) =
      (toProductFractionField r L K).comp ((rename Sum.inl).toRingHom.comp (map (algebraMap k K))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun x => ?_)
    · simp only [RingHom.comp_apply, map_C, extendCoaction_C, AlgHom.commutes,
        IsScalarTower.algebraMap_apply k K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
        toRightFactor_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, toProductFractionField_C]
    · simp [extendCoaction_X]
  exact RingHom.congr_fun h p

theorem extendCoaction_detPoly (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : extendAlongAction α (determinant r L K) = toProductFractionField r L K (rename Sum.inl (determinant r L K)) := by
  rw [← detPoly_map (R := k) (algebraMap k K), extendCoaction_map]

end

end Desingularization.FunctorialResolution.JetTubes
