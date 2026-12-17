import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ParameterUnits
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization
universe u

section

section
set_option synthInstance.maxHeartbeats 400000
variable {C : Type u} [CommRing C] {r : ℕ} (τ : Fin r → Fin 4) (l : Fin r → C)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_congr {T : Type u} [CommRing T] {c c' : C →+* T} {X X' L L' : Fin r → Tˣ}
    (hL : ∀ D, c (l D) = L D) (hL' : ∀ D, c' (l D) = L' D) (hc : c = c') (hX : X = X') (hLL : L = L') :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift τ l c X L hL = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift τ l c' X' L' hL' := by
  subst hc hX hLL; rfl

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_parameter_eq_xVariable_sq_mul_yVariable {D : Fin r} (hD : D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ) :
    algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) (l D) = Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)) ^ 2 *
      Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D)) := by
  rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq, ← map_pow, ← map_mul, ← sub_eq_zero, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.subset_span ⟨D, ?_⟩
  simp only [hD, if_true]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.yVariable_eq_zero_of_not_mem {D : Fin r} (hD : D ∉ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ) :
    (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.subset_span ⟨D, ?_⟩
  simp only [hD, if_false]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexProduct : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ) :=
  ∏ D, Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)) * algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) (l D)

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization : Type u := Localization.Away (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexProduct τ l)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.xVariable_dvd_vertexProduct (D : Fin r) : Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)) ∣ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexProduct τ l :=
  (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ D))
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameter_dvd_vertexProduct (D : Fin r) : algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) (l D) ∣ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexProduct τ l :=
  (dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ D))

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit (D : Fin r) : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ := (IsLocalization.Away.isUnit_of_dvd _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.xVariable_dvd_vertexProduct τ l D)).unit
noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit (D : Fin r) : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ := (IsLocalization.Away.isUnit_of_dvd _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameter_dvd_vertexProduct τ l D)).unit

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationVariableUnit (D : Fin r) : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ :=
  if τ D = 0 then _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit τ l D else if τ D = 1 then (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit τ l D)⁻¹ else if τ D = 2 then (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit τ l D)⁻¹ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit τ l D
    else (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit τ l D)⁻¹ * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit τ l D)⁻¹

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToVertexLocalization : MvPolynomial (Fin r) C →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l :=
  MvPolynomial.eval₂Hom (algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)) (fun D => (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationVariableUnit τ l D : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit_val (D : Fin r) : ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit τ l D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) = algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) (l D) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit, IsUnit.unit_spec, ← IsScalarTower.algebraMap_apply]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_polynomialToVertexLocalization_product : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToVertexLocalization τ l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct l)) := by
  have : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToVertexLocalization τ l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct l) = ((∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationVariableUnit τ l D * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit τ l D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) := by
    simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct, map_prod, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
      Units.coe_prod, Units.val_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit_val]
  rw [this]; exact Units.isUnit _

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ProductLocalization l →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l := IsLocalization.Away.lift (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct l) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_polynomialToVertexLocalization_product τ l)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization_algebraMap (p : MvPolynomial (Fin r) C) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization τ l (algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ProductLocalization l) p) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.polynomialToVertexLocalization τ l p :=
  IsLocalization.Away.lift_eq _ _ _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization_variableUnit (D : Fin r) : Units.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization τ l).toMonoidHom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationVariableUnit l D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationVariableUnit τ l D := by
  ext
  rw [Units.coe_map, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationVariableUnit, IsUnit.unit_spec]
  show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization τ l _ = _
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization_algebraMap]; simp

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization_parameterUnit (D : Fin r) : Units.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization τ l).toMonoidHom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationParameterUnit l D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit τ l D := by
  ext
  rw [Units.coe_map, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationParameterUnit, IsUnit.unit_spec]
  show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization τ l _ = _
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit_val]; simp

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization_comp : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization τ l).comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToProductLocalization τ l) = algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToProductLocalization, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.comp_vertexLift]
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_congr τ l _ (fun D => (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit_val τ l D).symm) (c' := algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)) (X' := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationVariableUnit τ l) (L' := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit τ l)
    (RingHom.ext fun a => by simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization_algebraMap]) (funext fun D => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization_variableUnit τ l D) (funext fun D => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization_parameterUnit τ l D)]
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply]
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_mk_C]
    exact IsScalarTower.algebraMap_apply C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) a
  · rintro (D | D)
    · simp only [RingHom.comp_apply]
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_xVariable]
      have hU : ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit τ l D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) =
          algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D))) := by
        rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit, IsUnit.unit_spec]
      rw [← hU]
      congr 1
      rcases _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fin_four_cases (τ D) with h | h | h | h <;> simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationVariableUnit, h]
    · simp only [RingHom.comp_apply]
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_yVariable]
      by_cases hD : D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ
      · have hrel := congrArg (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_parameter_eq_xVariable_sq_mul_yVariable τ l hD)
        rw [← IsScalarTower.algebraMap_apply, map_mul, map_pow, ← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit_val] at hrel
        have hU : ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit τ l D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) =
            algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D))) := by
          rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit, IsUnit.unit_spec]
        rw [← hU] at hrel
        set y := algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D)))
        have hxx : ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit τ l D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) * ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit τ l D)⁻¹ : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) = 1 := Units.mul_inv _
        have hll : ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit τ l D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) * ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit τ l D)⁻¹ : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) = 1 := Units.mul_inv _
        rcases (Finset.mem_filter.1 hD).2 with h | h
        · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationVariableUnit, h, Fin.reduceEq, if_true, if_false, Units.val_mul, Units.val_pow_eq_pow_val]
          linear_combination ((((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit τ l D)⁻¹ : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)) ^ 2 * hrel +
            (y * (((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit τ l D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) * ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationXUnit τ l D)⁻¹ : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) + 1)) * hxx
        · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationVariableUnit, h, Fin.reduceEq, if_true, if_false]
          symm
          refine Units.eq_inv_of_mul_eq_one_left ?_
          simp only [Units.val_mul, Units.val_pow_eq_pow_val]
          linear_combination (-(((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit τ l D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) * (((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit τ l D)⁻¹ : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) ^ 2)) *
            hrel + (((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit τ l D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) * ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalizationParameterUnit τ l D)⁻¹ : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l)ˣ) + 1) * hll
      · rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue_of_not_mem τ _ _ D hD, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.yVariable_eq_zero_of_not_mem τ l hD, map_zero]

end

section
set_option synthInstance.maxHeartbeats 400000
variable {C : Type u} [CommRing C] [IsDomain C] {r : ℕ} (τ : Fin r → Fin 4) (l : Fin r → C)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct_ne_zero (hl : ∀ D, l D ≠ 0) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct l ≠ 0 := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct, Finset.prod_ne_zero_iff]
  intro D _
  exact mul_ne_zero (MvPolynomial.X_ne_zero D) (by rw [Ne, MvPolynomial.C_eq_zero]; exact hl D)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_variableParameterProduct (hl : ∀ D, l D ≠ 0) : IsUnit (algebraMap (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct l)) :=
  isUnit_iff_ne_zero.2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct_ne_zero l hl)))

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions (hl : ∀ D, l D ≠ 0) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ProductLocalization l →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r := IsLocalization.Away.lift (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct l) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_variableParameterProduct l hl)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions_algebraMap (hl : ∀ D, l D ≠ 0) (p : MvPolynomial (Fin r) C) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions l hl (algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ProductLocalization l) p) = algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) p :=
  IsLocalization.Away.lift_eq _ _ _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions_injective (hl : ∀ D, l D ≠ 0) : Function.Injective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions l hl) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct l) z
  have h1 := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions l hl) hp
  rw [map_mul, hz, zero_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions_algebraMap] at h1
  have hp0 : p = 0 := IsFractionRing.injective (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) (by rw [map_zero]; exact h1.symm)
  rw [hp0, map_zero] at hp
  exact ((IsLocalization.Away.algebraMap_isUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableParameterProduct l)).pow n).mul_left_eq_zero.1 hp

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions_comp_vertex (hl : ∀ D, l D ≠ 0) : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions l hl).comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToProductLocalization τ l) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToProductLocalization, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.comp_vertexLift, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions]
  refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_congr τ l _ _ (RingHom.ext fun a => ?_) (funext fun D => ?_) (funext fun D => ?_)
  · simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions_algebraMap]
  · ext; rw [Units.coe_map, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationVariableUnit, IsUnit.unit_spec, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableUnit, Units.val_mk0]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions_algebraMap l hl _
  · ext; rw [Units.coe_map, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationParameterUnit, IsUnit.unit_spec, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterUnit, Units.val_mk0]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions_algebraMap l hl _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_pow_mul_eq_zero_of_vertexToRationalFunctions_eq_zero (hl : ∀ D, l D ≠ 0) {p : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)} (hp : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl p = 0) : ∃ k : ℕ, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexProduct τ l ^ k * p = 0 := by
  have h1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions l hl (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToProductLocalization τ l p) = 0 := by rw [← RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions_comp_vertex]; exact hp
  have h2 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToProductLocalization τ l p = 0 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToRationalFunctions_injective l hl (h1.trans (map_zero _).symm)
  have h3 : algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) p = 0 := by
    rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.productLocalizationToVertexLocalization_comp, RingHom.comp_apply, h2, map_zero]
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexProduct τ l)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization τ l) p).1 h3
  exact ⟨k, hk⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_xVariable (hl : ∀ D, l D ≠ 0) (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D))) =
    ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit τ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableUnit (C := C)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterUnit l hl) D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_xVariable _ _ _ _ _ _ D

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_yVariable (hl : ∀ D, l D ≠ 0) (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D))) =
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexYValue τ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableUnit (C := C)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.parameterUnit l hl) D := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_yVariable _ _ _ _ _ _ D

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_algebraMap (hl : ∀ D, l D ≠ 0) (a : C) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (algebraMap C _ a) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions a := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_algebraMap _ _ _ _ _ _ a

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_vertexToRationalFunctions_vertexProduct (hl : ∀ D, l D ≠ 0) : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexProduct τ l)) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexProduct, map_prod, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro D _
  rw [map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_xVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions_parameter l hl]
  exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variable_mem_of_vertexToRationalFunctions_mem (hl : ∀ D, l D ≠ 0) (S : Subfield (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r)) (hS : ∀ p, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl p ∈ S) (D : Fin r) :
    algebraMap (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) (MvPolynomial.X D) ∈ S := by
  have hx := hS (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D)))
  have hL := hS (algebraMap C _ (l D))
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_xVariable] at hx
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions_parameter l hl] at hL
  have hX : algebraMap (MvPolynomial (Fin r) C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) (MvPolynomial.X D) = ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableUnit (C := C) D : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r)ˣ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) := by
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variableUnit, Units.val_mk0]
  rw [hX]
  rcases _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fin_four_cases (τ D) with h | h | h | h
  · simpa [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit, h] using hx
  · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit, h, Fin.reduceEq, if_true, if_false] at hx
    rw [Units.val_inv_eq_inv_val] at hx
    simpa using S.inv_mem hx
  · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit, h, Fin.reduceEq, if_true, if_false, Units.val_mul] at hx
    have := S.mul_mem (S.inv_mem hL) hx
    rwa [← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul] at this
  · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexXUnit, h, Fin.reduceEq, if_true, if_false] at hx
    rw [Units.val_inv_eq_inv_val, Units.val_mul] at hx
    have := S.mul_mem (S.inv_mem hL) (S.inv_mem hx)
    rwa [inv_inv, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul] at this

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization
