import Desingularization.WeakFactorization.CharacterFamily.CoordinateBounds
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

namespace Desingularization.WeakFactorization.CharacterFamily
open Desingularization.WeakFactorization.WeightedMonomials

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

theorem int_eq_zero_of_mul_eq_sub {n x a b : ℤ} (hn : 0 < n) (h : n * x = a - b) (ha : 0 ≤ a) (ha' : a < n)
    (hb : 0 ≤ b) (hb' : b < n) : x = 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hx1 : x ≤ -1 := by omega
    nlinarith
  · exact hx
  · have hx1 : 1 ≤ x := by omega
    nlinarith

private lemma weight_add' (a b : Fin X.dim → ℤ) : X.weight (a + b) = X.weight a + X.weight b := by
  simp only [ToricChart.weight, map_add]

private lemma weight_sub' (a b : Fin X.dim → ℤ) : X.weight (a - b) = X.weight a - X.weight b := by
  simp only [ToricChart.weight, map_sub]

private lemma weight_zsmul' (n : ℤ) (a : Fin X.dim → ℤ) : X.weight (n • a) = n * X.weight a := by
  simp only [ToricChart.weight, map_zsmul, smul_eq_mul]

private lemma weight_exponentVectors' (B : ToricBasis X) (t : Fin B.numCoords ⊕ ↥B.UnitIndex ⊕ Fin B.numExtra) :
    X.weight (B.exponentVectors t) = 0 := by
  rcases B with ⟨_, _, _, _, _, _, hw, _, _⟩
  exact hw t

private lemma coefficients_exponentVectors' (B : ToricBasis X) (t t' : Fin B.numCoords ⊕ ↥B.UnitIndex ⊕ Fin B.numExtra) :
    B.coefficients t (B.exponentVectors t') = if t = t' then 1 else 0 := by
  rcases B with ⟨_, _, _, _, _, _, _, hc, _⟩
  exact hc t t'

private lemma weight_shiftedCharacter' (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (hχ : X.weight χ = 1) (v : ℤ) :
    X.weight (shiftedCharacter T χ v) = v := by
  have hev : ∀ t, X.weightHom (T.exponentVectors t) = 0 := fun t => by
    have h := weight_exponentVectors' T.toToricBasis t
    simpa [ToricChart.weight] using h
  rw [shiftedCharacter, quotientVector, weight_add', weight_zsmul', hχ]
  simp only [ToricChart.weight, map_add, map_sum, map_zsmul, hev, smul_zero, Finset.sum_const_zero, add_zero, mul_one]

theorem rationalExponent_periodic (T : ToricChartData X N sg R D) (hN : 0 < N) (χ : Fin X.dim → ℤ) (hχ : X.weight χ = 1) (l : ℤ) (i : Fin T.numCoords) :
    T.coordinateExponent i (shiftedCharacter T χ (l + N) - shiftedCharacter T χ l - T.weightMap) = 0 := by
  have hs : ∀ v, X.weight (shiftedCharacter T χ v) = v := weight_shiftedCharacter' T χ hχ
  set m := shiftedCharacter T χ (l + N) - shiftedCharacter T χ l - T.weightMap with hm
  have hwm : X.weight m = 0 := by
    rw [hm, weight_sub', weight_sub', hs, hs, T.weightMap_spec]; ring
  have hb1 := coordinate_bounds T hN χ (l + N) i
  have hb2 := coordinate_bounds T hN χ l i
  have key : (N : ℤ) * T.coordShifted i m =
      T.coordShifted i ((N : ℤ) • shiftedCharacter T χ (l + N) - (l + N) • T.weightMap) -
        T.coordShifted i ((N : ℤ) • shiftedCharacter T χ l - l • T.weightMap) := by
    rw [hm]; simp only [map_sub, map_add, map_zsmul, smul_eq_mul]; ring
  have h0 := int_eq_zero_of_mul_eq_sub (by exact_mod_cast hN) key hb1.1 hb1.2 hb2.1 hb2.2
  rw [ToricChartData.coordinateExponent, hwm, zero_smul, sub_zero, map_zsmul, smul_eq_mul, h0]
  simp

private lemma unitShifted_quotientVector' (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (v : ℤ)
    (j : ↥T.UnitIndex) : T.unitShifted j (quotientVector T χ v) = -(v * χ j) := by
  rw [quotientVector, ToricBasis.unitShifted]
  simp only [map_add, map_sum, map_zsmul, coefficients_exponentVectors', smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

private lemma toricChartData_fields' (T : ToricChartData X N sg R D) :
    R ∈ _root_.Desingularization.LogRegularModels.spec (X.adjoinMonomials T.exponentSet) ∧
    (∀ (j : ↥T.UnitIndex) (m : Fin X.dim → ℤ), X.weight m = 0 → T.unitShifted j m = m j) ∧
    (∀ j ∈ T.UnitIndex, T.weightMap j = 0) ∧
    (∀ e ∈ X.exponentCone, (∀ i, 0 ≤ T.coordShifted i ((N : ℤ) • e - X.weight e • T.weightMap)) ∧
      ∀ j : ↥T.UnitIndex, 0 ≤ T.unitShifted j ((N : ℤ) • e - X.weight e • T.weightMap)) := by
  rcases T with ⟨B, W, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  exact ⟨h3, h7, h8, h11⟩

theorem monomial_generator_mem (T : ToricChartData X N sg R D) (hOK : GoodChart X) (hN : 0 < N) (χ : Fin X.dim → ℤ) (hχ : X.weight χ = 1)
    (w : ℤ) (m : Fin X.dim → ℤ) (hm : m ∈ X.exponentCone) :
    X.monomial (m + shiftedCharacter T χ (w - X.weight m) - shiftedCharacter T χ w) ∈ R := by
  have hs : ∀ v, X.weight (shiftedCharacter T χ v) = v := weight_shiftedCharacter' T χ hχ
  have hF := toricChartData_fields' T
  have hNpos : (0 : ℤ) < N := by exact_mod_cast hN
  set e := m + shiftedCharacter T χ (w - X.weight m) - shiftedCharacter T χ w with he
  have hwe : X.weight e = 0 := by
    rw [he, weight_sub', weight_add', hs, hs]; ring
  have hexp : e ∈ T.exponentSet := by
    rw [ToricBasis.exponentSet, Set.mem_ofPred_eq]
    refine ⟨hwe, fun i => ?_, fun j => ?_⟩
    · have hb1 := coordinate_bounds T hN χ (w - X.weight m) i
      have hb2 := coordinate_bounds T hN χ w i
      have hA := (hF.2.2.2 m hm).1 i
      have key : (N : ℤ) * T.coordShifted i e =
          T.coordShifted i ((N : ℤ) • m - X.weight m • T.weightMap) +
            T.coordShifted i ((N : ℤ) • shiftedCharacter T χ (w - X.weight m) - (w - X.weight m) • T.weightMap) -
              T.coordShifted i ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) := by
        rw [he]; simp only [map_sub, map_add, map_zsmul, smul_eq_mul]; ring
      by_contra hneg
      push Not at hneg
      have hle : T.coordShifted i e ≤ -1 := by omega
      nlinarith
    · have hA := (hF.2.2.2 m hm).2 j
      have hrel : (N : ℤ) * T.unitShifted j χ - T.unitShifted j T.weightMap = (N : ℤ) * χ j := by
        have hz : X.weight ((N : ℤ) • χ - T.weightMap) = 0 := by
          rw [weight_sub', weight_zsmul', hχ, T.weightMap_spec]; ring
        have h7 := hF.2.1 j _ hz
        rw [map_sub, map_zsmul, smul_eq_mul] at h7
        rw [h7, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hF.2.2.1 j j.2, sub_zero]
      have hqa : ∀ v, T.unitShifted j (shiftedCharacter T χ v) = v * T.unitShifted j χ - v * χ j := by
        intro v
        rw [shiftedCharacter, map_add, map_zsmul, smul_eq_mul, unitShifted_quotientVector']
        ring
      have hue : T.unitShifted j e = T.unitShifted j m +
          T.unitShifted j (shiftedCharacter T χ (w - X.weight m)) - T.unitShifted j (shiftedCharacter T χ w) := by
        rw [he, map_sub, map_add]
      rw [hqa, hqa] at hue
      have hA' : T.unitShifted j ((N : ℤ) • m - X.weight m • T.weightMap) =
          (N : ℤ) * T.unitShifted j m - X.weight m * T.unitShifted j T.weightMap := by
        rw [map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
      have key : (N : ℤ) * T.unitShifted j e = T.unitShifted j ((N : ℤ) • m - X.weight m • T.weightMap) := by
        rw [hA', hue]; linear_combination (-(X.weight m)) * hrel
      by_contra hneg
      push Not at hneg
      have hle : T.unitShifted j e ≤ -1 := by omega
      nlinarith
  obtain ⟨p, -, hRp⟩ := hF.1
  rw [hRp, _root_.Desingularization.LogRegularModels.localizationAt]
  apply Algebra.subset_adjoin
  left
  rw [SetLike.mem_coe, ToricChart.adjoinMonomials]
  apply Algebra.subset_adjoin
  right
  exact ⟨e, hexp, rfl⟩

private lemma mem_spanIn_iff' {R : Subalgebra k K} {G : Set K} {x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R G ↔ x ∈ Submodule.span R G := Iff.rfl

theorem span_subset (R : Subalgebra k K) (G : Set K) (hG : G ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R G ⊆ R := by
  intro x hx
  rw [mem_spanIn_iff'] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hG hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul a y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem a.2 hy

private lemma monomial_add' (a b : Fin X.dim → ℤ) : X.monomial (a + b) = X.monomial a * X.monomial b := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

private lemma monomial_ne_zero' (a : Fin X.dim → ℤ) : X.monomial a ≠ 0 := by
  simp only [ToricChart.monomial]; exact Units.ne_zero _

private lemma monomial_sub' (a b : Fin X.dim → ℤ) : X.monomial (a - b) = X.monomial a * (X.monomial b)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq₀ (monomial_ne_zero' b), ← monomial_add', sub_add_cancel]

theorem graded_ideal_eq_chart_ideal (c : ℤ → Fin X.dim → ℤ) (S : Finset ℤ) (w : ℤ)
    (hoo : ∀ v, weightedSections (chartWeightIdeal X (sg * N)) N sg v R = _root_.Desingularization.LogRegularModels.spanIn R {X.monomial (c v)})
    (hR : ∀ m ∈ X.exponentCone, X.monomial (m + c (w - X.weight m) - c w) ∈ R) :
    gradedIdealSum (chartWeightIdeal X) N sg S w R = coefficientIdeal X c S w R := by
  set u := X.monomial (c w) with hu
  have hu0 : u ≠ 0 := monomial_ne_zero' _
  have hid : ∀ m, X.monomial (m + c (w - X.weight m) - c w) * u = X.monomial m * X.monomial (c (w - X.weight m)) := by
    intro m
    rw [monomial_sub', monomial_add', hu, mul_assoc, inv_mul_cancel₀ (monomial_ne_zero' _), mul_one]
  ext f
  rw [gradedIdealSum, coefficientIdeal, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, hf⟩
    have hu_mem : u ∈ weightedSections (chartWeightIdeal X (sg * N)) N sg w R := by
      rw [hoo, mem_spanIn_iff']; exact Submodule.subset_span rfl
    have h1 := hf u hu_mem
    rw [mem_spanIn_iff'] at h1
    have h2 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.mulRight R u⁻¹) h1
    rw [LinearMap.mulRight_apply, mul_inv_cancel_right₀ hu0] at h2
    rw [mem_spanIn_iff']
    refine (Submodule.span_le.mpr ?_) h2
    rintro _ ⟨t, ⟨l, hl, a, ha, g', hg', rfl⟩, rfl⟩
    rw [hoo, mem_spanIn_iff'] at hg'
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hg'
    rw [SetLike.mem_coe, LinearMap.mulRight_apply, mul_smul_comm, smul_mul_assoc]
    apply Submodule.smul_mem
    rw [chartWeightIdeal, mem_spanIn_iff'] at ha
    have h3 := Submodule.apply_mem_span_image_of_mem_span
      (LinearMap.mulRight R (X.monomial (c (w - l)) * u⁻¹)) ha
    rw [LinearMap.mulRight_apply, ← mul_assoc] at h3
    refine (Submodule.span_le.mpr ?_) h3
    rintro _ ⟨_, ⟨m, ⟨hm, hml⟩, rfl⟩, rfl⟩
    subst hml
    apply Submodule.subset_span
    refine ⟨_, ⟨m, hm, hl, rfl⟩, ?_⟩
    rw [LinearMap.mulRight_apply, ← mul_assoc, eq_mul_inv_iff_mul_eq₀ hu0, hid]
  · intro hf
    have hfspan : f ∈ Submodule.span R (X.monomial '' {f | ∃ m ∈ X.exponentCone, X.weight m ∈ S ∧ f = m + c (w - X.weight m) - c w}) := by
      rw [← mem_spanIn_iff']; exact hf
    refine ⟨?_, ?_⟩
    · refine span_subset R _ ?_ hf
      rintro _ ⟨_, ⟨m, hm, -, rfl⟩, rfl⟩
      exact hR m hm
    · intro g hg
      rw [hoo, mem_spanIn_iff'] at hg
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hg
      rw [mul_smul_comm, mem_spanIn_iff']
      apply Submodule.smul_mem
      have h2 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.mulRight R u) hfspan
      rw [LinearMap.mulRight_apply] at h2
      refine (Submodule.span_le.mpr ?_) h2
      rintro _ ⟨_, ⟨_, ⟨m, hm, hS, rfl⟩, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mulRight_apply, hid]
      apply Submodule.subset_span
      refine ⟨X.weight m, hS, X.monomial m, ?_, X.monomial (c (w - X.weight m)), ?_, rfl⟩
      · rw [chartWeightIdeal, mem_spanIn_iff']
        exact Submodule.subset_span ⟨m, ⟨hm, rfl⟩, rfl⟩
      · rw [hoo, mem_spanIn_iff']
        exact Submodule.subset_span rfl

end Desingularization.WeakFactorization.CharacterFamily
