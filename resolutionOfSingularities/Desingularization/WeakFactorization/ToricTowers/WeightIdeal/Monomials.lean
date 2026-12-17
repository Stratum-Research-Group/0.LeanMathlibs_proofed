import Desingularization.WeakFactorization.ToricTowers.MonomialSpan.MonomialSpan
import Desingularization.WeakFactorization.ToricTowers.LocallyPrincipalWeightedIdeal
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.TorusChart.CenterTransversality SpanUnit MonomialSpan

universe u

namespace WeightIdeal
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomial_add (X : ToricChart k K) (m m' : Fin X.dim → ℤ) : X.monomial (m + m') = X.monomial m * X.monomial m' := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

theorem monomial_neg (X : ToricChart k K) (m : Fin X.dim → ℤ) : X.monomial (-m) = (X.monomial m)⁻¹ := by
  simp only [ToricChart.monomial, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]

theorem monomial_sub (X : ToricChart k K) (m m' : Fin X.dim → ℤ) : X.monomial (m - m') = X.monomial m * (X.monomial m')⁻¹ := by
  rw [sub_eq_add_neg, monomial_add, monomial_neg]

theorem weight_add (X : ToricChart k K) (m m' : Fin X.dim → ℤ) : X.weight (m + m') = X.weight m + X.weight m' := by
  simp only [ToricChart.weight, map_add]
theorem weight_sub (X : ToricChart k K) (m m' : Fin X.dim → ℤ) : X.weight (m - m') = X.weight m - X.weight m' := by
  simp only [ToricChart.weight, map_sub]
theorem weight_neg (X : ToricChart k K) (m : Fin X.dim → ℤ) : X.weight (-m) = - X.weight m := by
  simp only [ToricChart.weight, map_neg]
theorem weight_smul (X : ToricChart k K) (z : ℤ) (m : Fin X.dim → ℤ) : X.weight (z • m) = z * X.weight m := by
  simp only [ToricChart.weight, map_zsmul, smul_eq_mul]

theorem isUnit_mul {R : Subalgebra k K} {a b : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨R.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha3 hb3

theorem isUnit_of_le {R R' : Subalgebra k K} (h : R ≤ R') {a : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) : _root_.Desingularization.LogRegularModels.IsUnitIn R' a := by
  exact ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem int_nonneg_of_div_nonneg {a : ℤ} {N : ℕ} (hN : 0 < N) (h : 0 ≤ (a : ℚ) / N) : 0 ≤ a := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have h' : (0 : ℚ) ≤ a := by
    have := mul_nonneg h hNq.le
    rwa [div_mul_cancel₀ _ hNq.ne'] at this
  exact_mod_cast h'

theorem int_lt_of_div_lt_one {a : ℤ} {N : ℕ} (hN : 0 < N) (h : (a : ℚ) / N < 1) : a < N := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have h' : (a : ℚ) < N := (div_lt_one hNq).mp h
  exact_mod_cast h'

theorem mul_mem_span_image {R : Subalgebra k K} {S : Set K} {f : K} (c : K) (hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    c * f ∈ _root_.Desingularization.LogRegularModels.spanIn R ((c * ·) '' S) := by
  show c * f ∈ (Submodule.span R ((c * ·) '' S) : Set K)
  have hf' : f ∈ Submodule.span R S := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

theorem monomial_mem_iff (W : ToricChartData X N sg R D) (hCO : GoodChart X) {m : Fin X.dim → ℤ} (hm : X.weight m = 0) :
    X.monomial m ∈ R ↔ (∀ i, 0 ≤ W.coordShifted i m) ∧ ∀ j, 0 ≤ W.unitShifted j m := by
  unfold GoodChart at hCO
  rw [(hCO.2.2 N sg R D W).2.2.2 m hm]
  show (X.weight m = 0 ∧ _ ∧ _) ↔ _
  exact ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩

theorem isUnit_monomial_of_coordinates_eq_zero (W : ToricChartData X N sg R D) (hCO : GoodChart X) {m : Fin X.dim → ℤ} (hm : X.weight m = 0)
    (hx : ∀ i, W.coordShifted i m = 0) (hu : ∀ j, W.unitShifted j m = 0) : _root_.Desingularization.LogRegularModels.IsUnitIn R (X.monomial m) := by
  unfold GoodChart at hCO
  have h := (hCO.2.2 N sg R D W).2.2.1 m hm
  simp only [hx, hu, zpow_zero, Finset.prod_const_one, mul_one, div_one] at h
  exact h

private lemma isUnitIn_iff_isUnit_mk {R : Subalgebra k K} {x : K} (hx : x ∈ R) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R x ↔ IsUnit (⟨x, hx⟩ : R) := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    refine IsUnit.of_mul_eq_one (⟨x⁻¹, hinv⟩ : R) ?_
    exact Subtype.ext (mul_inv_cancel₀ h0)
  · rintro ⟨u, hu⟩
    have hmul : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
    rw [hu] at hmul
    have hK : x * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
      have := congrArg (fun y : R => (y : K)) hmul
      simpa using this
    have h0 : x ≠ 0 := left_ne_zero_of_mul_eq_one hK
    refine ⟨hx, h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hK]
    exact SetLike.coe_mem _

private lemma spanIn_subset_of_forall_mem {R : Subalgebra k K} {S : Set K} (hS : ∀ s ∈ S, s ∈ R)
    {f : K} (hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : f ∈ R := by
  have hf' : f ∈ Submodule.span R S := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

private lemma exists_isUnitIn_of_mem_spanIn {R : Subalgebra k K} (hRl : IsLocalRing R) {S : Set K}
    (hS : ∀ s ∈ S, s ∈ R) {f : K} (hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn R S)
    (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R f) :
    ∃ s ∈ S, _root_.Desingularization.LogRegularModels.IsUnitIn R s := by
  haveI := hRl
  by_contra hne'
  have hne : ∀ s ∈ S, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R s :=
    fun s hs hsu => hne' ⟨s, hs, hsu⟩
  let P : Submodule R K := Submodule.map (Algebra.linearMap R K) (IsLocalRing.maximalIdeal R)
  have hSP : S ⊆ P := by
    intro s hs
    refine ⟨⟨s, hS s hs⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    exact hne s hs ((isUnitIn_iff_isUnit_mk (hS s hs)).mpr hunit)
  have hf' : f ∈ Submodule.span R S := hf
  have hfP : f ∈ P := Submodule.span_le.mpr hSP hf'
  obtain ⟨y, hy, hyf⟩ := hfP
  have hfR : f ∈ R := hu.1
  have hyeq : y = ⟨f, hfR⟩ := Subtype.ext hyf
  rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hyeq] at hy
  exact hy ((isUnitIn_iff_isUnit_mk hfR).mp hu)

theorem offset_monomials_isUnit (W : ToricChartData X N sg R D) (hCO : GoodChart X) (hN : 0 < N) (hRl : IsLocalRing R) (cf : CoefficientFamily W)
    (hlt : ∀ l i, W.coordinateExponent i (cf.coefficient l) < 1) (h1 : ∀ l, (1 : K) ∈ chartWeightIdeal X l R) :
    (∀ l (w : ℤ), ∃ m ∈ X.exponentCone, X.weight m = l ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R (X.monomial (m + cf.coefficient (w - X.weight m) - cf.coefficient w))) ∧
    ∀ w : ℤ, _root_.Desingularization.LogRegularModels.IsUnitIn R (X.monomial ((N : ℤ) • cf.coefficient w - w • W.weightMap)) := by
  have hwM : X.weight W.weightMap = N := W.3
  have hcw : ∀ l, X.weight (cf.coefficient l) = l := cf.2
  have hmon0 : ∀ e : Fin X.dim → ℤ, X.monomial e ≠ 0 := fun e => by
    unfold ToricChart.monomial; exact Units.ne_zero _
  
  have key : ∀ m ∈ X.exponentCone, ∀ p q : ℤ, X.weight m + p - q = 0 →
      X.monomial (m + cf.coefficient p - cf.coefficient q) ∈ R := by
    intro m hm p q hpq
    have hwt : X.weight (m + cf.coefficient p - cf.coefficient q) = 0 := by
      rw [weight_sub, weight_add, hcw, hcw]; exact hpq
    refine (monomial_mem_iff W hCO hwt).mpr ⟨fun i => ?_, fun j => ?_⟩
    · have hA := (W.13 m hm).1 i
      have hB := cf.4 p i
      have hC := hlt q i
      rw [ToricChartData.coordinateExponent.eq_1, hcw] at hB hC
      have hB' := int_nonneg_of_div_nonneg hN hB
      have hC' := int_lt_of_div_lt_one hN hC
      simp only [map_sub, map_add, map_zsmul, smul_eq_mul] at hA hB' hC' ⊢
      have hNpos : (0 : ℤ) < N := by exact_mod_cast hN
      by_contra hneg'
      have hneg := not_le.mp hneg'
      have hle : W.coordShifted i m + W.coordShifted i (cf.coefficient p)
          - W.coordShifted i (cf.coefficient q) ≤ -1 := by omega
      have hmul := mul_le_mul_of_nonneg_left hle hNpos.le
      have hpu : (X.weight m + p - q) * W.coordShifted i W.weightMap = 0 := by rw [hpq]; ring
      nlinarith
    · rw [W.9 j _ hwt]
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [cf.3 p j.1 j.2, cf.3 q j.1 j.2, add_zero, sub_zero]
      have hm' : ∀ t : Fin X.dim, (t : ℕ) < X.numPolynomialCoords → 0 ≤ m t := hm
      exact hm' j.1 (show X.numBoundaryCoords ≤ (j.1 : ℕ) ∧ (j.1 : ℕ) < X.numPolynomialCoords from
        W.toToricBasis.4 j.1 j.2).2
  have part1 : ∀ l (w : ℤ), ∃ m ∈ X.exponentCone, X.weight m = l ∧
      _root_.Desingularization.LogRegularModels.IsUnitIn R
        (X.monomial (m + cf.coefficient (w - X.weight m) - cf.coefficient w)) := by
    intro l w
    have hshift : ∀ m : Fin X.dim → ℤ, X.monomial (cf.coefficient (w - l) - cf.coefficient w) * X.monomial m =
        X.monomial (m + cf.coefficient (w - l) - cf.coefficient w) := by
      intro m; rw [← monomial_add]; congr 1; abel
    have hshift' : ∀ m : Fin X.dim → ℤ,
        (X.monomial (cf.coefficient (w - l) - cf.coefficient w))⁻¹ * X.monomial m =
        X.monomial (m + cf.coefficient w - cf.coefficient (w - l)) := by
      intro m; rw [← monomial_neg, ← monomial_add]; congr 1; abel
    have hgen1 : ∀ s ∈ (X.monomial (cf.coefficient (w - l) - cf.coefficient w) * ·) ''
        (X.monomial '' {m | m ∈ X.exponentCone ∧ X.weight m = l}), s ∈ R := by
      rintro s ⟨_, ⟨m, ⟨hm, hml⟩, rfl⟩, rfl⟩
      show X.monomial (cf.coefficient (w - l) - cf.coefficient w) * X.monomial m ∈ R
      rw [hshift]
      exact key m hm (w - l) w (by rw [hml]; ring)
    have hgen2 : ∀ s ∈ ((X.monomial (cf.coefficient (w - l) - cf.coefficient w))⁻¹ * ·) ''
        (X.monomial '' {m | m ∈ X.exponentCone ∧ X.weight m = -l}), s ∈ R := by
      rintro s ⟨_, ⟨m, ⟨hm, hml⟩, rfl⟩, rfl⟩
      show (X.monomial (cf.coefficient (w - l) - cf.coefficient w))⁻¹ * X.monomial m ∈ R
      rw [hshift']
      exact key m hm w (w - l) (by rw [hml]; ring)
    have hspan1 := mul_mem_span_image (X.monomial (cf.coefficient (w - l) - cf.coefficient w))
      (by have h := h1 l; rw [chartWeightIdeal.eq_1] at h; exact h)
    have hspan2 := mul_mem_span_image (X.monomial (cf.coefficient (w - l) - cf.coefficient w))⁻¹
      (by have h := h1 (-l); rw [chartWeightIdeal.eq_1] at h; exact h)
    rw [mul_one] at hspan1 hspan2
    have hgR := spanIn_subset_of_forall_mem hgen1 hspan1
    have hginvR := spanIn_subset_of_forall_mem hgen2 hspan2
    have hgu : _root_.Desingularization.LogRegularModels.IsUnitIn R
        (X.monomial (cf.coefficient (w - l) - cf.coefficient w)) := ⟨hgR, hmon0 _, hginvR⟩
    obtain ⟨_, ⟨_, ⟨m, ⟨hm, hml⟩, rfl⟩, rfl⟩, hs⟩ := exists_isUnitIn_of_mem_spanIn hRl hgen1 hspan1 hgu
    refine ⟨m, hm, hml, ?_⟩
    rw [hml, ← hshift]
    exact hs
  refine ⟨part1, fun w => ?_⟩
  have hzero : ∀ e : Fin X.dim → ℤ, X.weight e = 0 →
      _root_.Desingularization.LogRegularModels.IsUnitIn R (X.monomial e) → ∀ i, W.coordShifted i e = 0 := by
    intro e he hu i
    have ha := ((monomial_mem_iff W hCO he).mp hu.1).1 i
    have hneg : X.weight (-e) = 0 := by rw [weight_neg, he, neg_zero]
    have hb := ((monomial_mem_iff W hCO hneg).mp (by rw [monomial_neg]; exact hu.2.2)).1 i
    rw [map_neg] at hb
    omega
  have hv : X.weight ((N : ℤ) • cf.coefficient w - w • W.weightMap) = 0 := by
    rw [weight_sub, weight_smul, weight_smul, hcw, hwM]; ring
  refine isUnit_monomial_of_coordinates_eq_zero W hCO hv (fun i => ?_) (fun j => ?_)
  · obtain ⟨m, hm, hml, hu⟩ := part1 (-w) 0
    have hwt : X.weight (m + cf.coefficient (0 - X.weight m) - cf.coefficient 0) = 0 := by
      rw [weight_sub, weight_add, hcw, hcw]; ring
    have he := hzero _ hwt hu i
    rw [hml, show (0 : ℤ) - -w = w by ring] at he
    have hA := (W.13 m hm).1 i
    rw [hml] at hA
    have hB := cf.4 w i
    have hB0 := cf.4 0 i
    have hC0 := hlt 0 i
    rw [ToricChartData.coordinateExponent.eq_1, hcw] at hB hB0 hC0
    have hB' := int_nonneg_of_div_nonneg hN hB
    have hB0' := int_nonneg_of_div_nonneg hN hB0
    have hC0' := int_lt_of_div_lt_one hN hC0
    simp only [map_sub, map_add, map_zsmul, smul_eq_mul, zero_mul, sub_zero, neg_mul] at he hA hB' hB0' hC0' ⊢
    have hNpos : (0 : ℤ) < N := by exact_mod_cast hN
    have hc0 : W.coordShifted i (cf.coefficient 0) = 0 := by
      rcases lt_trichotomy (W.coordShifted i (cf.coefficient 0)) 0 with h | h | h
      · nlinarith
      · exact h
      · have : (1 : ℤ) ≤ W.coordShifted i (cf.coefficient 0) := h
        nlinarith
    rw [hc0] at he
    have hmul : (N : ℤ) * (W.coordShifted i m + W.coordShifted i (cf.coefficient w)) = 0 := by
      rw [show W.coordShifted i m + W.coordShifted i (cf.coefficient w) = 0 by linarith]; ring
    nlinarith
  · rw [W.9 j _ hv]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [cf.3 w j.1 j.2, W.10 j.1 j.2]
    ring

end WeightIdeal
end Desingularization.WeakFactorization.ToricTowers
