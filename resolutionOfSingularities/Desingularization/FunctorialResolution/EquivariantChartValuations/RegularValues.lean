import Desingularization.Functorial.StableCharts.StableCharts
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
open MvPolynomial

universe u

namespace Desingularization.FunctorialResolution.EquivariantChartValuations

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {κ : Type u} [Field κ] [Algebra k κ]

noncomputable def embedPolynomials (σ : Type) (A : Subalgebra k K) : MvPolynomial σ A →+* FractionRing (MvPolynomial σ K) :=
  (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).comp (MvPolynomial.map A.val.toRingHom)

theorem embedPolynomials_injective (σ : Type) (A : Subalgebra k K) : Function.Injective (embedPolynomials σ A) := by
  unfold embedPolynomials
  exact (IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).comp
    (MvPolynomial.map_injective _ Subtype.val_injective)

theorem embed_eq_embedPolynomials (r L : ℕ) (A : Subalgebra k K) : Desingularization.Functorial.StableCharts.toFunctionField r L A = embedPolynomials (Coordinate r L) A := rfl

def HasRegularValue {σ : Type} (A : Subalgebra k K) (E : MvPolynomial σ A →+* HahnRing κ) (F : FractionRing (MvPolynomial σ K))
    (c : HahnRing κ) : Prop :=
  ∃ P Q : MvPolynomial σ A, F * embedPolynomials σ A Q = embedPolynomials σ A P ∧ IsUnit (E Q) ∧ E P = c * E Q

section
variable {σ : Type} {A : Subalgebra k K} {E : MvPolynomial σ A →+* HahnRing κ}

theorem HasRegularValue.unique {F : FractionRing (MvPolynomial σ K)} {c c' : HahnRing κ} (h : HasRegularValue A E F c) (h' : HasRegularValue A E F c') :
    c = c' := by
  obtain ⟨P, Q, e, hQ, hP⟩ := h
  obtain ⟨P', Q', e', hQ', hP'⟩ := h'
  have key : embedPolynomials σ A (P * Q') = embedPolynomials σ A (P' * Q) := by
    rw [map_mul, map_mul, ← e, ← e']
    ring
  have h2 := congrArg E (embedPolynomials_injective σ A key)
  rw [map_mul, map_mul, hP, hP'] at h2
  apply (hQ.mul hQ').mul_left_inj.mp
  linear_combination h2

theorem hasRegularValue_embedPolynomials (P : MvPolynomial σ A) : HasRegularValue A E (embedPolynomials σ A P) (E P) := by
  exact ⟨P, 1, by rw [map_one, mul_one], by rw [map_one]; exact isUnit_one, by rw [map_one, mul_one]⟩

theorem hasRegularValue_zero : HasRegularValue A E 0 0 := by
  have h := hasRegularValue_embedPolynomials (A := A) (E := E) (0 : MvPolynomial σ A)
  rwa [map_zero, map_zero] at h

theorem hasRegularValue_one : HasRegularValue A E 1 1 := by
  have h := hasRegularValue_embedPolynomials (A := A) (E := E) (1 : MvPolynomial σ A)
  rwa [map_one, map_one] at h

theorem HasRegularValue.add {F G : FractionRing (MvPolynomial σ K)} {c d : HahnRing κ} (hF : HasRegularValue A E F c) (hG : HasRegularValue A E G d) :
    HasRegularValue A E (F + G) (c + d) := by
  obtain ⟨P, Q, eF, hQ, hP⟩ := hF
  obtain ⟨P', Q', eG, hQ', hP'⟩ := hG
  refine ⟨P * Q' + P' * Q, Q * Q', ?_, ?_, ?_⟩
  · simp only [map_add, map_mul]
    linear_combination embedPolynomials σ A Q' * eF + embedPolynomials σ A Q * eG
  · rw [map_mul]; exact hQ.mul hQ'
  · simp only [map_add, map_mul]
    linear_combination E Q' * hP + E Q * hP'

theorem HasRegularValue.mul {F G : FractionRing (MvPolynomial σ K)} {c d : HahnRing κ} (hF : HasRegularValue A E F c) (hG : HasRegularValue A E G d) :
    HasRegularValue A E (F * G) (c * d) := by
  obtain ⟨P, Q, eF, hQ, hP⟩ := hF
  obtain ⟨P', Q', eG, hQ', hP'⟩ := hG
  refine ⟨P * P', Q * Q', ?_, ?_, ?_⟩
  · simp only [map_mul]
    linear_combination (G * embedPolynomials σ A Q') * eF + embedPolynomials σ A P * eG
  · rw [map_mul]; exact hQ.mul hQ'
  · simp only [map_mul]
    linear_combination E P' * hP + c * E Q * hP'

theorem HasRegularValue.neg {F : FractionRing (MvPolynomial σ K)} {c : HahnRing κ} (hF : HasRegularValue A E F c) : HasRegularValue A E (-F) (-c) := by
  obtain ⟨P, Q, eF, hQ, hP⟩ := hF
  refine ⟨-P, Q, ?_, hQ, ?_⟩
  · rw [map_neg]; linear_combination -eF
  · rw [map_neg]; linear_combination -hP

theorem HasRegularValue.pow {F : FractionRing (MvPolynomial σ K)} {c : HahnRing κ} (hF : HasRegularValue A E F c) (n : ℕ) :
    HasRegularValue A E (F ^ n) (c ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hasRegularValue_one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hF

theorem HasRegularValue.sum {ι : Type*} (s : Finset ι) {F : ι → FractionRing (MvPolynomial σ K)} {c : ι → HahnRing κ}
    (h : ∀ i ∈ s, HasRegularValue A E (F i) (c i)) : HasRegularValue A E (∑ i ∈ s, F i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact hasRegularValue_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem HasRegularValue.inv {F : FractionRing (MvPolynomial σ K)} {c : HahnRing κ} (hF : HasRegularValue A E F c) (hc : IsUnit c) :
    HasRegularValue A E F⁻¹ (↑hc.unit⁻¹ : HahnRing κ) := by
  obtain ⟨P, Q, e, hQ, hP⟩ := hF
  have hF0 : F ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e
    have hP0 : P = 0 := embedPolynomials_injective σ A (by rw [← e, map_zero])
    have hu : IsUnit (c * E Q) := hc.mul hQ
    rw [← hP, hP0, map_zero] at hu
    exact not_isUnit_zero hu
  refine ⟨Q, P, ?_, ?_, ?_⟩
  · rw [← e, inv_mul_cancel_left₀ hF0]
  · rw [hP]; exact hc.mul hQ
  · rw [hP, ← mul_assoc, hc.val_inv_mul, one_mul]

theorem HasRegularValue.ne_zero {F : FractionRing (MvPolynomial σ K)} {c : HahnRing κ} (hF : HasRegularValue A E F c) (hc : IsUnit c) :
    F ≠ 0 := by
  intro h0
  obtain ⟨P, Q, e, hQ, hP⟩ := hF
  rw [h0, zero_mul] at e
  have hP0 : P = 0 := embedPolynomials_injective σ A (by rw [← e, map_zero])
  have hu : IsUnit (c * E Q) := hc.mul hQ
  rw [← hP, hP0, map_zero] at hu
  exact not_isUnit_zero hu

theorem HasRegularValue.of_mul_eq {F : FractionRing (MvPolynomial σ K)} {P Q : MvPolynomial σ A}
    (e : F * embedPolynomials σ A Q = embedPolynomials σ A P) (hQ : IsUnit (E Q)) : HasRegularValue A E F (E P * ↑hQ.unit⁻¹) := by
  exact ⟨P, Q, e, hQ, by rw [mul_assoc, hQ.val_inv_mul, mul_one]⟩

theorem HasRegularValue.eval_eq_mul {F : FractionRing (MvPolynomial σ K)} {c : HahnRing κ} (hF : HasRegularValue A E F c) {P Q : MvPolynomial σ A}
    (e : F * embedPolynomials σ A Q = embedPolynomials σ A P) (hQ : IsUnit (E Q)) : E P = c * E Q := by
  rw [hF.unique (HasRegularValue.of_mul_eq e hQ), mul_assoc, hQ.val_inv_mul, mul_one]

end

theorem norm_lt_one_iff_not_isUnit {x : HahnRing κ} : hahnNorm x < 1 ↔ ¬ IsUnit x := by
  rw [HahnNorm.isUnit_iff_hahnNorm_eq_one]
  exact ⟨ne_of_lt, fun h => lt_of_le_of_ne (HahnNorm.hahnNorm_le_one x) h⟩

theorem isUnit_one_sub_of_not_isUnit {x : HahnRing κ} (hx : ¬ IsUnit x) : IsUnit (1 - x) := by
  rw [HahnNorm.isUnit_iff_hahnNorm_eq_one]
  have hx1 : hahnNorm x < 1 := norm_lt_one_iff_not_isUnit.mpr hx
  refine le_antisymm (HahnNorm.hahnNorm_le_one _) (not_lt.mp fun hlt => ?_)
  have h := HahnNorm.hahnNorm_add_le_max (1 - x) x
  rw [sub_add_cancel, HahnNorm.hahnNorm_one] at h
  exact absurd h (not_le.mpr (max_lt hlt hx1))

theorem exists_hasRegularValue_norm_le_of_mem_span {r L : ℕ} (A : Subalgebra k K) (E : MvPolynomial (Coordinate r L) A →+* HahnRing κ)
    (B : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)) (hB : ∀ b ∈ B, ∃ c, HasRegularValue A E b c) {T : Set K} (hT : T ⊆ A) {N : ℝ}
    (hN0 : 0 ≤ N) (hN : ∀ t (ht : t ∈ T), hahnNorm (E (C ⟨t, hT ht⟩)) ≤ N) {F : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}
    (hF : F ∈ _root_.Desingularization.LogRegularModels.spanIn B (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) '' T)) : ∃ c, HasRegularValue A E F c ∧ hahnNorm c ≤ N := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hF
  rw [SetLike.mem_coe] at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    refine ⟨E (C ⟨t, hT ht⟩), ?_, hN t ht⟩
    have h2 : embedPolynomials (Coordinate r L) A (C ⟨t, hT ht⟩) = algebraMap K _ t :=
      toFunctionField_C A ⟨t, hT ht⟩
    rw [← h2]
    exact hasRegularValue_embedPolynomials _
  | zero => exact ⟨0, hasRegularValue_zero, by rw [HahnNorm.hahnNorm_zero]; exact hN0⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcN⟩ := hx
    obtain ⟨d, hd, hdN⟩ := hy
    exact ⟨c + d, hc.add hd, (HahnNorm.hahnNorm_add_le_max c d).trans (max_le hcN hdN)⟩
  | smul b x _ hx =>
    obtain ⟨v, hv, hvN⟩ := hx
    obtain ⟨cb, hcb⟩ := hB b b.2
    refine ⟨cb * v, ?_, ?_⟩
    · rw [Subalgebra.smul_def, smul_eq_mul]
      exact hcb.mul hv
    · rw [HahnNorm.hahnNorm_mul]
      calc hahnNorm cb * hahnNorm v ≤ 1 * N :=
            mul_le_mul (HahnNorm.hahnNorm_le_one cb) hvN (HahnNorm.hahnNorm_nonneg v) zero_le_one
        _ = N := one_mul N

theorem exists_hasRegularValue_of_isUnit_det {r L : ℕ} {A : Subalgebra k K} {E : MvPolynomial (Coordinate r L) A →+* HahnRing κ}
    (hD : IsUnit (E (determinant r L A))) {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hc : c ∈ coordinateRing r L A) : ∃ v, HasRegularValue A E c v := by
  obtain ⟨P, N, e⟩ := hasPowerDenominator_det_of_mem A hc
  have hQ : IsUnit (E (determinant r L A ^ N)) := by rw [map_pow]; exact hD.pow N
  refine ⟨_, HasRegularValue.of_mul_eq (P := P) (Q := determinant r L A ^ N) ?_ hQ⟩
  rw [map_pow]
  exact e

private lemma hahnNorm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → HahnRing κ)
    (h : ∀ i ∈ s, ¬ IsUnit (f i)) : hahnNorm (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, HahnNorm.hahnNorm_zero]; exact one_pos
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (HahnNorm.hahnNorm_add_le_max _ _).trans_lt (max_lt
      (norm_lt_one_iff_not_isUnit.mpr (h a (Finset.mem_insert_self a s)))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem exists_chart_with_isUnit_of_isUnit_det {r L : ℕ} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {ι Λ : Type} [Fintype Λ] {A : ι → Subalgebra k K}
    {ci cj : Λ → ι} {h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hch : IsChartCover α A ci cj h) (i : ι)
    (E : MvPolynomial (Coordinate r L) (A i) →+* HahnRing κ) (hD : IsUnit (E (determinant r L (A i)))) :
    ∃ w, ci w = i ∧ ∃ s : MvPolynomial (Coordinate r L) (A i), IsUnit (E s) ∧
      ∀ c ∈ localizedCoordinateRing r L (A i) (h w), Desingularization.Functorial.StableCharts.HasPowerDenominator (A i) s c := by
  classical
  obtain ⟨cw, hcw, hsum⟩ := hch.2 i
  have hh : ∀ w, ci w = i → h w ∈ coordinateRing r L (A i) := by
    intro w hw
    have h1 := hch.1 w
    rw [hw] at h1
    exact h1
  have hu : ∀ N : ℕ, IsUnit (E (determinant r L (A i) ^ N)) := fun N => by
    rw [map_pow]; exact hD.pow N
  have rep : ∀ x ∈ coordinateRing r L (A i), ∃ (P : MvPolynomial (Coordinate r L) (A i)) (N : ℕ),
      x * embedPolynomials (Coordinate r L) (A i) (determinant r L (A i) ^ N) =
        embedPolynomials (Coordinate r L) (A i) P := by
    intro x hx
    obtain ⟨P, N, e⟩ := hasPowerDenominator_det_of_mem (A i) hx
    exact ⟨P, N, by rw [map_pow]; exact e⟩
  choose! Ph Nh hPh using fun w (hw : ci w = i) => rep (h w) (hh w hw)
  choose vc hvc using fun w => exists_hasRegularValue_of_isUnit_det hD (hcw w)
  have hvh : ∀ w, ci w = i → HasRegularValue (A i) E (h w) (E (Ph w) * ↑(hu (Nh w)).unit⁻¹) :=
    fun w hw => HasRegularValue.of_mul_eq (hPh w hw) (hu (Nh w))
  have main : ∀ S : Finset Λ, (∀ w ∈ S, ci w = i) → ∑ w ∈ S, cw w * h w = 1 →
      ∃ w ∈ S, IsUnit (vc w * (E (Ph w) * ↑(hu (Nh w)).unit⁻¹)) := by
    intro S hS hs
    have hv : HasRegularValue (A i) E (∑ w ∈ S, cw w * h w)
        (∑ w ∈ S, vc w * (E (Ph w) * ↑(hu (Nh w)).unit⁻¹)) :=
      HasRegularValue.sum S fun w hw => (hvc w).mul (hvh w (hS w hw))
    rw [hs] at hv
    have h1 := hv.unique hasRegularValue_one
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hlt := hahnNorm_sum_lt_one S _ hno
    rw [h1, HahnNorm.hahnNorm_one] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨w, hwS, hunit⟩ := main _ (fun w hw => (Finset.mem_filter.1 hw).2) hsum
  have hw : ci w = i := (Finset.mem_filter.1 hwS).2
  have hvU := isUnit_of_mul_isUnit_right hunit
  have hEP : E (Ph w) = (E (Ph w) * ↑(hu (Nh w)).unit⁻¹) * E (determinant r L (A i) ^ Nh w) :=
    (hvh w hw).eval_eq_mul (hPh w hw) (hu (Nh w))
  refine ⟨w, hw, determinant r L (A i) * Ph w, ?_, ?_⟩
  · rw [map_mul, hEP]
    exact hD.mul (hvU.mul (hu (Nh w)))
  · intro c hc
    refine hasPowerDenominator_of_mem_away (A i) (m := Nh w) ?_ hc
    rw [← map_pow]
    exact hPh w hw

end Desingularization.FunctorialResolution.EquivariantChartValuations
