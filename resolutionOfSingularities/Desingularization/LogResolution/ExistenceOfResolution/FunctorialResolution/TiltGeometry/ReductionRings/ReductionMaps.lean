import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing.ComparisonRing
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.ReductionMaps
open MvPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime] {n nB : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.span_p_le_span_p_boundary : Ideal.span {((p : ℕ) : S)} ≤ Ideal.span {((p : ℕ) : S), ∏ i, C.coord i ^ C.α i} :=
  Ideal.span_mono (by simp)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C := Ideal.Quotient.factor (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.span_p_le_span_p_boundary (p := p) C)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary_mk (s : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary (p := p) C (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ s := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary_surjective : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary (p := p) C) :=
  Ideal.Quotient.factor_surjective _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.exists_lift_constantCoeff_one (h₀ : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)) (h0 : constantCoeff h₀ = 1) :
    ∃ h1 : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p), constantCoeff h1 = 1 ∧ MvPolynomial.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary (p := p) C) h1 = h₀ := by
  obtain ⟨q, hq⟩ := MvPolynomial.map_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary_surjective (p := p) C) h₀
  refine ⟨q - MvPolynomial.C (constantCoeff q) + 1, ?_, ?_⟩
  · simp
  · rw [map_add, map_sub, map_one, MvPolynomial.map_C, hq, ← constantCoeff_map, hq, h0, map_one]
    ring

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.variablesIdeal {R : Type u} [CommRing R] (f : MvPolynomial (Fin nB) R) : Ideal (Localization.Away f) :=
  Ideal.span (Set.range fun l => algebraMap (MvPolynomial (Fin nB) R) (Localization.Away f) (X l))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero {R : Type u} [CommRing R] (f : MvPolynomial (Fin nB) R) (hf : constantCoeff f = 1) :
    Localization.Away f →+* R :=
  IsLocalization.Away.lift f (g := constantCoeff) (by rw [hf]; exact isUnit_one)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_algebraMap {R : Type u} [CommRing R] (f : MvPolynomial (Fin nB) R) (hf : constantCoeff f = 1)
    (q : MvPolynomial (Fin nB) R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero f hf (algebraMap _ _ q) = constantCoeff q :=
  IsLocalization.lift_eq _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.sub_C_constantCoeff_mem_span_X {R : Type u} [CommRing R] (q : MvPolynomial (Fin nB) R) :
    q - MvPolynomial.C (constantCoeff q) ∈ Ideal.span (Set.range (X : Fin nB → MvPolynomial (Fin nB) R)) := by
  have hr : Set.range (X : Fin nB → MvPolynomial (Fin nB) R) = X '' Set.univ := Set.image_univ.symm
  rw [hr, MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hm0 : m = 0 := by
    ext i
    exact hcon i (Set.mem_univ i)
  rw [hm0, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_C, if_pos rfl, ← constantCoeff_eq, sub_self] at hm
  exact hm rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.map_span_X_eq_variablesIdeal {R : Type u} [CommRing R] (f : MvPolynomial (Fin nB) R) :
    (Ideal.span (Set.range (X : Fin nB → MvPolynomial (Fin nB) R))).map (algebraMap _ (Localization.Away f)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.variablesIdeal f := by
  rw [Ideal.map_span, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.variablesIdeal, ← Set.range_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.sub_evalAtZero_mem {R : Type u} [CommRing R] (f : MvPolynomial (Fin nB) R) (hf : constantCoeff f = 1)
    (x : Localization.Away f) :
    x - algebraMap (MvPolynomial (Fin nB) R) (Localization.Away f) (MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero f hf x)) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.variablesIdeal f := by
  obtain ⟨⟨q, ⟨_, k, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers f) x
  simp only at hx
  have hev : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero f hf x = constantCoeff q := by
    have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero f hf) hx
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_algebraMap, map_pow, hf, one_pow, mul_one] at this
    exact this
  have hu : IsUnit (algebraMap (MvPolynomial (Fin nB) R) (Localization.Away f) (f ^ k)) :=
    IsLocalization.map_units (M := Submonoid.powers f) _ ⟨f ^ k, k, rfl⟩
  rw [hev, ← Ideal.mul_unit_mem_iff_mem _ hu, sub_mul, hx, ← map_mul, ← map_sub, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.map_span_X_eq_variablesIdeal]
  refine Ideal.mem_map_of_mem _ ?_
  have h1 : q - MvPolynomial.C (constantCoeff q) * f ^ k =
      (q - MvPolynomial.C (constantCoeff q)) - MvPolynomial.C (constantCoeff q) * (f ^ k - MvPolynomial.C (constantCoeff (f ^ k))) := by
    rw [map_pow, hf, one_pow, MvPolynomial.C_1]
    ring
  rw [h1]
  exact Ideal.sub_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.sub_C_constantCoeff_mem_span_X q) (Ideal.mul_mem_left _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.sub_C_constantCoeff_mem_span_X _))

section
variable {C} (h₀ : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)) (h1 : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p))
  (hmap : MvPolynomial.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary (p := p) C) h1 = h₀)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap : Localization.Away h1 →+* Localization.Away h₀ :=
  IsLocalization.Away.lift h1 (g := (algebraMap _ (Localization.Away h₀)).comp (MvPolynomial.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary (p := p) C)))
    (by rw [RingHom.comp_apply, hmap]; exact IsLocalization.Away.algebraMap_isUnit h₀)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap_algebraMap (q : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap h₀ h1 hmap (algebraMap _ _ q) = algebraMap _ _ (MvPolynomial.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary (p := p) C) q) :=
  IsLocalization.lift_eq _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap_surjective : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap h₀ h1 hmap) := by
  intro w
  obtain ⟨⟨q, ⟨_, k, rfl⟩⟩, hw⟩ := IsLocalization.surj (Submonoid.powers h₀) w
  simp only at hw
  obtain ⟨q', rfl⟩ := MvPolynomial.map_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary_surjective (p := p) C) q
  have hu1 : IsUnit (algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) (Localization.Away h1) (h1 ^ k)) :=
    IsLocalization.map_units (M := Submonoid.powers h1) _ ⟨h1 ^ k, k, rfl⟩
  refine ⟨algebraMap _ _ q' * ↑hu1.unit⁻¹, ?_⟩
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap h₀ h1 hmap (algebraMap _ _ (h1 ^ k)) = algebraMap _ _ (h₀ ^ k) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap_algebraMap, map_pow, hmap]
  have hinv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap h₀ h1 hmap (↑hu1.unit⁻¹) * algebraMap _ _ (h₀ ^ k) = 1 := by
    rw [← e1, ← map_mul, IsUnit.val_inv_mul hu1, map_one]
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap_algebraMap]
  calc algebraMap _ _ (MvPolynomial.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary (p := p) C) q') * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap h₀ h1 hmap (↑hu1.unit⁻¹)
      = w * algebraMap _ _ (h₀ ^ k) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap h₀ h1 hmap (↑hu1.unit⁻¹) := by rw [hw]
    _ = w := by rw [mul_assoc, mul_comm (algebraMap _ _ (h₀ ^ k)), hinv, mul_one]

end

section
variable {C} (h₀ : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)) (h1 : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p))
  (hmap : MvPolynomial.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary (p := p) C) h1 = h₀) (hc1 : constantCoeff h1 = 1) (hc0 : constantCoeff h₀ = 1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_reductionMap (x : Localization.Away h1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero h₀ hc0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap h₀ h1 hmap x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary (p := p) C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero h1 hc1 x) := by
  have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero h₀ hc0).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap h₀ h1 hmap) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary (p := p) C).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero h1 hc1) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h1)
    refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_algebraMap, constantCoeff_map]
  exact congrArg (fun φ => φ x) this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.exists_lift_evalAtZero (w : Localization.Away h₀) (k0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p) (hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero h₀ hc0 w = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionModBoundary (p := p) C k0) :
    ∃ w' : Localization.Away h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap h₀ h1 hmap w' = w ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero h1 hc1 w' = k0 := by
  obtain ⟨w1, hw1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap_surjective h₀ h1 hmap w
  refine ⟨w1 - algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) (Localization.Away h1) (MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero h1 hc1 w1)) +
    algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) (Localization.Away h1) (MvPolynomial.C k0), ?_, ?_⟩
  · rw [map_add, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionMap_algebraMap, MvPolynomial.map_C, MvPolynomial.map_C, hw1, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_reductionMap h₀ h1 hmap hc1 hc0, hw1,
      hw, sub_add_cancel]
  · rw [map_add, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero_algebraMap, constantCoeff_C, constantCoeff_C, sub_self, zero_add]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.ReductionMaps
