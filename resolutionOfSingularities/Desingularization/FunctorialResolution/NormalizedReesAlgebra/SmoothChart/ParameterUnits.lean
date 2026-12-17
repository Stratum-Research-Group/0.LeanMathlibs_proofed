import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ParameterUnits
universe u

section

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fin_four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

section
set_option synthInstance.maxHeartbeats 400000
variable {C : Type u} [CommRing C] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet (τ : Fin r → Fin 4) : Finset (Fin r) := Finset.univ.filter fun D => τ D = 1 ∨ τ D = 2

section
variable {T : Type u} [CommRing T] (τ : Fin r → Fin 4)

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit (X L : Fin r → Tˣ) (D : Fin r) : Tˣ :=
  if τ D = 0 then X D else if τ D = 1 then (X D)⁻¹ else if τ D = 2 then L D * X D else (L D * X D)⁻¹

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue (X L : Fin r → Tˣ) (D : Fin r) : T :=
  if τ D = 1 then ((L D * X D ^ 2 : Tˣ) : T) else if τ D = 2 then (((L D * X D ^ 2)⁻¹ : Tˣ) : T) else 0

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameter_sub_vertexX_sq_mul_vertexY_eq_zero (X L : Fin r → Tˣ) (D : Fin r) (hD : D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ) :
    (L D : T) - (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit τ X L D : T) ^ 2 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue τ X L D = 0 := by
  rcases (Finset.mem_filter.1 hD).2 with h | h
  · have e : ((X D)⁻¹ ^ 2 * (L D * X D ^ 2) : Tˣ) = L D := by
      rw [mul_comm, mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, mul_one]
    simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue, h, Fin.reduceEq, if_false, if_true]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, e, sub_self]
  · have e : ((L D * X D) ^ 2 * (L D * X D ^ 2)⁻¹ : Tˣ) = L D := by
      rw [mul_inv_eq_iff_eq_mul, mul_pow, pow_two (L D), mul_assoc]
    simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue, h, Fin.reduceEq, if_false, if_true]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, e, sub_self]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue_of_not_mem (X L : Fin r → Tˣ) (D : Fin r) (hD : D ∉ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue τ X L D = 0 := by
  have h : ¬ (τ D = 1 ∨ τ D = 2) := fun h => hD (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  push Not at h
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue, h.1, h.2, if_false]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexRelations_le_ker (l : Fin r → C) (c : C →+* T) (X L : Fin r → Tˣ) (hL : ∀ D, c (l D) = L D) :
    (Ideal.span (Set.range fun D : Fin r =>
      (if D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ then MvPolynomial.C (l D) - MvPolynomial.X (Sum.inl D) ^ 2 * MvPolynomial.X (Sum.inr D)
      else MvPolynomial.X (Sum.inr D) : MvPolynomial (Fin r ⊕ Fin r) C))) ≤
      RingHom.ker (MvPolynomial.eval₂Hom c (Sum.elim (fun D => (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit τ X L D : T)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue τ X L))) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨D, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    by_cases hD : D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ
    · simp only [hD, if_true, map_sub, map_mul, map_pow, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_X, Sum.elim_inl, Sum.elim_inr, hL]
      exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameter_sub_vertexX_sq_mul_vertexY_eq_zero τ X L D hD
    · simp only [hD, if_false, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr]
      exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue_of_not_mem τ X L D hD

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift (l : Fin r → C) (c : C →+* T) (X L : Fin r → Tˣ) (hL : ∀ D, c (l D) = L D) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ) →+* T :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom c (Sum.elim (fun D => (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit τ X L D : T)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue τ X L)))
    (fun _ ha => RingHom.mem_ker.1 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexRelations_le_ker τ l c X L hL ha))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_algebraMap (l : Fin r → C) (c : C →+* T) (X L : Fin r → Tˣ) (hL : ∀ D, c (l D) = L D) (a : C) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift τ l c X L hL (algebraMap C _ a) = c a := by
  rw [← Ideal.Quotient.mk_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift, Ideal.Quotient.lift_mk, MvPolynomial.algebraMap_eq]
  simp

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_mk_C (l : Fin r → C) (c : C →+* T) (X L : Fin r → Tˣ) (hL : ∀ D, c (l D) = L D) (a : C) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift τ l c X L hL (Ideal.Quotient.mk _ (MvPolynomial.C a)) = c a := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift, Ideal.Quotient.lift_mk]
  simp

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_xVariable (l : Fin r → C) (c : C →+* T) (X L : Fin r → Tˣ) (hL : ∀ D, c (l D) = L D) (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift τ l c X L hL (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D))) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit τ X L D := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift, Ideal.Quotient.lift_mk]
  simp

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_yVariable (l : Fin r → C) (c : C →+* T) (X L : Fin r → Tˣ) (hL : ∀ D, c (l D) = L D) (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift τ l c X L hL (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D))) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue τ X L D := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift, Ideal.Quotient.lift_mk]
  simp

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.map_vertexXUnit {T' : Type u} [CommRing T'] (φ : T →+* T') (X L : Fin r → Tˣ) (D : Fin r) :
    Units.map φ.toMonoidHom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit τ X L D) =
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit τ (fun D => Units.map φ.toMonoidHom (X D)) (fun D => Units.map φ.toMonoidHom (L D)) D := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit
  split_ifs <;> simp [map_inv, map_mul]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.map_vertexYValue {T' : Type u} [CommRing T'] (φ : T →+* T') (X L : Fin r → Tˣ) (D : Fin r) :
    φ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue τ X L D) =
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue τ (fun D => Units.map φ.toMonoidHom (X D)) (fun D => Units.map φ.toMonoidHom (L D)) D := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue
  split_ifs
  · rw [← map_pow (Units.map φ.toMonoidHom), ← map_mul (Units.map φ.toMonoidHom), Units.coe_map]; rfl
  · rw [← map_pow (Units.map φ.toMonoidHom), ← map_mul (Units.map φ.toMonoidHom), Units.coe_map_inv]; rfl
  · exact map_zero φ

end

end

section
set_option synthInstance.maxHeartbeats 400000
variable {C : Type u} [CommRing C] {r : ℕ} (τ : Fin r → Fin 4) (l : Fin r → C)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.comp_parameter_eq_unit_map {T T' : Type u} [CommRing T] [CommRing T'] (φ : T →+* T') (c : C →+* T) (L : Fin r → Tˣ)
    (hL : ∀ D, c (l D) = L D) (D : Fin r) : (φ.comp c) (l D) = (Units.map φ.toMonoidHom (L D) : T') := by
  rw [RingHom.comp_apply, hL D, Units.coe_map]; rfl

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.comp_vertexLift {T T' : Type u} [CommRing T] [CommRing T'] (φ : T →+* T') (c : C →+* T) (X L : Fin r → Tˣ)
    (hL : ∀ D, c (l D) = L D) :
    φ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift τ l c X L hL) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift τ l (φ.comp c) (fun D => Units.map φ.toMonoidHom (X D))
      (fun D => Units.map φ.toMonoidHom (L D)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.comp_parameter_eq_unit_map l φ c L hL) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply]
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_mk_C, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_mk_C, RingHom.comp_apply]
  · rintro (D | D)
    · simp only [RingHom.comp_apply]
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_xVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_xVariable, ← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.map_vertexXUnit]; rfl
    · simp only [RingHom.comp_apply]
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_yVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_yVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.map_vertexYValue]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct : MvPolynomial (Fin r) C := ∏ D, MvPolynomial.X D * MvPolynomial.C (l D)
abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ProductLocalization : Type u := Localization.Away (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct l)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variable_dvd_variableParameterProduct (D : Fin r) : MvPolynomial.X D ∣ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct l :=
  (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ D))
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameter_dvd_variableParameterProduct (D : Fin r) : MvPolynomial.C (l D) ∣ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct l :=
  (dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ D))

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationVariableUnit (D : Fin r) : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ProductLocalization l)ˣ := (IsLocalization.Away.isUnit_of_dvd _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variable_dvd_variableParameterProduct l D)).unit
noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationParameterUnit (D : Fin r) : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ProductLocalization l)ˣ := (IsLocalization.Away.isUnit_of_dvd _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameter_dvd_variableParameterProduct l D)).unit

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToProductLocalization : C →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ProductLocalization l := (algebraMap (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ProductLocalization l)).comp MvPolynomial.C

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToProductLocalization_parameter (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToProductLocalization l (l D) = ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationParameterUnit l D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ProductLocalization l)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ProductLocalization l) := by rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationParameterUnit, IsUnit.unit_spec]; rfl

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToProductLocalization : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ) →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ProductLocalization l := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift τ l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToProductLocalization l) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationVariableUnit l) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationParameterUnit l) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToProductLocalization_parameter l)

variable [IsDomain C]

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions (C : Type u) [CommRing C] (r : ℕ) : Type u := FractionRing (MvPolynomial (Fin r) C)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions : C →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r := (algebraMap (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r)).comp MvPolynomial.C

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variable_ne_zero (D : Fin r) : algebraMap (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) (MvPolynomial.X D) ≠ 0 :=
  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero D))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constant_parameter_ne_zero (hl : ∀ D, l D ≠ 0) (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (C := C) (r := r) (l D) ≠ 0 := by
  show algebraMap (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) (MvPolynomial.C (l D)) ≠ 0
  refine IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ?_)
  rw [Ne, MvPolynomial.C_eq_zero]; exact hl D

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableUnit (D : Fin r) : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r)ˣ := Units.mk0 _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variable_ne_zero (C := C) D)
noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterUnit (hl : ∀ D, l D ≠ 0) (D : Fin r) : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r)ˣ := Units.mk0 _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constant_parameter_ne_zero l hl D)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions_parameter (hl : ∀ D, l D ≠ 0) (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (C := C) (r := r) (l D) = ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterUnit l hl D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterUnit, Units.val_mk0]

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions (hl : ∀ D, l D ≠ 0) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ) →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift τ l _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableUnit (C := C)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterUnit l hl) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions_parameter l hl)

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ParameterUnits
