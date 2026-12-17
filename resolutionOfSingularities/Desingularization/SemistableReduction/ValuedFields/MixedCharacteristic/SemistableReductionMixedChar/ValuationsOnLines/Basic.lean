import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.ValuationsOnLines.Defs
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AffineLine

section
variable {E K : Type u} [Field E] [Field K] [Algebra E K] {vE : Valuation E ℝ≥0} {v : Valuation K ℝ≥0}

theorem C_mem (B : Subalgebra vE.integer K) {e : E} (he : vE e ≤ 1) : algebraMap E K e ∈ B :=
  B.algebraMap_mem (⟨e, he⟩ : vE.integer)

variable (v) in
def baseRing (B : Subalgebra vE.integer K) (y : K) : Prop :=
  ∃ (e : E) (a b : K), e ≠ 0 ∧ a ∈ B ∧ b ∈ B ∧ v a = 1 ∧ v b = 1 ∧ y * b = algebraMap E K e * a

variable {B : Subalgebra vE.integer K}

theorem baseRing.map_C {e : E} (he : e ≠ 0) : baseRing v B (algebraMap E K e) :=
  ⟨e, 1, 1, he, B.one_mem, B.one_mem, map_one v, map_one v, rfl⟩

theorem baseRing.map_one : baseRing v B (1 : K) := by
  have := baseRing.map_C (v := v) (B := B) (one_ne_zero : (1 : E) ≠ 0)
  rwa [_root_.map_one] at this

theorem baseRing.map_mul {y y' : K} (h : baseRing v B y) (h' : baseRing v B y') : baseRing v B (y * y') := by
  obtain ⟨e, a, b, he, ha, hb, va, vb, hy⟩ := h
  obtain ⟨e', a', b', he', ha', hb', va', vb', hy'⟩ := h'
  refine ⟨e * e', a * a', b * b', mul_ne_zero he he', B.mul_mem ha ha', B.mul_mem hb hb',
    by rw [_root_.map_mul, va, va', one_mul], by rw [_root_.map_mul, vb, vb', one_mul], ?_⟩
  rw [_root_.map_mul]
  calc y * y' * (b * b') = (y * b) * (y' * b') := by ring
    _ = algebraMap E K e * algebraMap E K e' * (a * a') := by rw [hy, hy']; ring

theorem baseRing.ne_zero {y : K} (h : baseRing v B y) : y ≠ 0 := by
  obtain ⟨e, a, b, he, -, -, va, -, hy⟩ := h
  rintro rfl
  rw [zero_mul] at hy
  have ha : a ≠ 0 := by rintro rfl; rw [map_zero] at va; exact zero_ne_one va
  exact mul_ne_zero ((map_ne_zero (algebraMap E K)).2 he) ha hy.symm

theorem baseRing.map_inv {y : K} (h : baseRing v B y) : baseRing v B y⁻¹ := by
  have hy0 := h.ne_zero
  obtain ⟨e, a, b, he, ha, hb, va, vb, hy⟩ := h
  have he' : algebraMap E K e ≠ 0 := (map_ne_zero (algebraMap E K)).2 he
  refine ⟨e⁻¹, b, a, inv_ne_zero he, hb, ha, vb, va, ?_⟩
  rw [map_inv₀]
  field_simp
  rw [mul_comm, ← hy, mul_comm]

theorem baseRing.map_div {y y' : K} (h : baseRing v B y) (h' : baseRing v B y') : baseRing v B (y / y') := by
  rw [div_eq_mul_inv]; exact h.map_mul h'.map_inv

theorem baseRing.map_multiset_prod (s : Multiset K) (h : ∀ y ∈ s, baseRing v B y) : baseRing v B s.prod := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero]; exact baseRing.map_one
  | cons y s ih =>
    rw [Multiset.prod_cons]
    exact (h y (Multiset.mem_cons.2 (Or.inl rfl))).map_mul
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem aeval_eq_prod [IsAlgClosed E] (t : K) (P : E[X]) :
    aeval t P = algebraMap E K P.leadingCoeff * (P.roots.map fun α => t - algebraMap E K α).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  intro α _
  simp

theorem map_aeval [IsAlgClosed E] (t : K) (P : E[X]) (hP : P ≠ 0)
    (h : ∀ α ∈ P.roots, baseRing v B (t - algebraMap E K α)) :
    baseRing v B (aeval t P) := by
  rw [aeval_eq_prod]
  refine (baseRing.map_C (leadingCoeff_ne_zero.2 hP)).map_mul (baseRing.map_multiset_prod _ fun y hy => ?_)
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hy
  exact h α hα

theorem baseRing.map_algebraMap (h : ∀ a : E, v (algebraMap E K a) = vE a) {y : K} (hy : baseRing v B y) (h1 : v y ≤ 1) :
    ∃ b ∈ B, v b = 1 ∧ y * b ∈ B := by
  obtain ⟨e, a, b, -, ha, hb, va, vb, he⟩ := hy
  refine ⟨b, hb, vb, ?_⟩
  rw [he]
  refine B.mul_mem (C_mem B ?_) ha
  have := congrArg v he
  rw [_root_.map_mul, _root_.map_mul, va, vb, mul_one, mul_one, h] at this
  rw [← this]; exact h1

end

section
variable {E K : Type u} [Field E] [Field K] [Algebra E K] (vE : Valuation E ℝ≥0) (v : Valuation K ℝ≥0)
  (h : ∀ a : E, v (algebraMap E K a) = vE a)

theorem isUnit_of_valuation_eq_one (b : v.integer) (hb : v (b : K) = 1) : IsUnit b := by
  have hb0 : (b : K) ≠ 0 := by intro h0; rw [h0, map_zero] at hb; exact zero_ne_one hb
  refine isUnit_iff_exists_inv.2 ⟨⟨(b : K)⁻¹, ?_⟩, Subtype.ext ?_⟩
  · rw [Valuation.mem_integer_iff, map_inv₀, hb, inv_one]
  · push_cast; exact mul_inv_cancel₀ hb0

noncomputable def inclusion : letI := FormalSmoothness.integralAlgebra vE v h; v.integer →ₐ[vE.integer] K :=
  letI := FormalSmoothness.integralAlgebra vE v h
  { v.integer.subtype with commutes' := fun _ => rfl }

theorem inclusion_apply (x : v.integer) : inclusion vE v h x = (x : K) := rfl

theorem valuation_eq_of_residue_eq (s : Set v.integer) (x : v.integer)
    (hx : ∃ b ∈ Algebra.adjoin vE.integer ((fun y : v.integer => (y : K)) '' s), v b = 1 ∧ (x : K) * b ∈
      Algebra.adjoin vE.integer ((fun y : v.integer => (y : K)) '' s)) :
    letI := FormalSmoothness.integralAlgebra vE v h
    x ∈ AlgClosedReduction.center (Algebra.adjoin vE.integer s) := by
  letI := FormalSmoothness.integralAlgebra vE v h
  have hm : Algebra.adjoin vE.integer ((fun y : v.integer => (y : K)) '' s) =
      (Algebra.adjoin vE.integer s).map (inclusion vE v h) :=
    (AlgHom.map_adjoin (inclusion vE v h) s).symm
  obtain ⟨b, hb, vb, hxb⟩ := hx
  rw [hm] at hb hxb
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨a', ha', hab⟩ := hxb
  refine ⟨b', hb', isUnit_of_valuation_eq_one v b' vb, ?_⟩
  have : x * b' = a' := Subtype.ext hab.symm
  rw [this]; exact ha'

theorem transcendental_of_isIntegral (z : v.integer) (hz : Transcendental E (z : K)) :
    letI := FormalSmoothness.integralAlgebra vE v h
    Transcendental vE.integer z := by
  letI := FormalSmoothness.integralAlgebra vE v h
  have h1 : Transcendental vE.integer (z : K) := hz.restrictScalars Subtype.val_injective
  rw [transcendental_iff] at h1 ⊢
  intro p hp
  apply h1
  have := congrArg (inclusion vE v h) hp
  rwa [← aeval_algHom_apply, map_zero] at this

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AffineLine
