import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.HenselLifting
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ChartRingHomKernel.ChartRingHom
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace BinomialSeriesExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section

theorem mem_center_of_mem {B : Subalgebra (valuationRing k w) Ω} {g : Ω} (hg : g ∈ B) : g ∈ center w B :=
  ⟨g, hg, 1, B.one_mem, map_one w, (div_one g).symm⟩

theorem center_mono {B B' : Subalgebra (valuationRing k w) Ω} (h : B ≤ B') : center w B ≤ center w B' := by
  rintro _ ⟨g, hg, h', hh, h1, rfl⟩
  exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem center_le_one {B : Subalgebra (valuationRing k w) Ω} (hB : ∀ f ∈ B, w f ≤ 1) {x : Ω} (hx : x ∈ center w B) : w x ≤ 1 := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  rw [map_div₀, h1, div_one]; exact hB g hg

theorem center_inv_mem {B : Subalgebra (valuationRing k w) Ω} {x : Ω} (hx : x ∈ center w B) (h1 : w x = 1) : x⁻¹ ∈ center w B := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hx
  have hg1 : w g = 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
  exact ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩

theorem center_isUnit {B : Subalgebra (valuationRing k w) Ω} (x : center w B) (h1 : w (x : Ω) = 1) : IsUnit x := by
  have hx0 : (x : Ω) ≠ 0 := by intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
  refine isUnit_iff_exists_inv.2 ⟨⟨(x : Ω)⁻¹, center_inv_mem x.2 h1⟩, ?_⟩
  apply Subtype.ext
  simp [hx0]

theorem adjoin_le_one {s : Set Ω} (hs : ∀ x ∈ s, w x ≤ 1) :
    ∀ x ∈ Algebra.adjoin (valuationRing k w) s, w x ≤ 1 := fun x hx =>
  (Algebra.adjoin_le (S := integralAlgebra (k := k) (w := w)) (fun y hy => hs y hy)) hx

end


section
variable {l : IntermediateField k Ω} {S : MonomialChart w l} {θ : Ω} {G : Polynomial Ω}
  {Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X]} {i : S.Index} {w₀ θ₀ U' : Ω}

structure ExpansionHypotheses (S : MonomialChart w l) (θ : Ω) (G : Polynomial Ω) (Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X]) (i : S.Index)
    (w₀ θ₀ U' : Ω) : Prop where
  indep : AlgebraicIndependent k S.parameter
  std : S.IsStandard θ G
  hGt : specialization Gt (translatedCoordinate S) = G
  ti : S.parameter i = w₀ + valuationAt S i w₀ * U'
  U1 : w U' < 1
  root0 : (specialization Gt (update S i w₀)).eval θ₀ = 0
  dθ : w (θ - θ₀) < 1

theorem valuation_cases (S : MonomialChart w l) (i : S.Index) (z : Ω) : valuationAt S i z = z ∨ valuationAt S i z = 1 := by
  rcases i with i | i <;> simp [valuationAt]

theorem update_self (S : MonomialChart w l) (i : S.Index) (z : Ω) : update S i z (some i) = z := by
  unfold update; exact Function.update_self _ _ _

theorem update_ne (S : MonomialChart w l) {i j : S.Index} (z : Ω) (h : j ≠ i) : update S i z (some j) = S.parameter j := by
  unfold update; exact Function.update_of_ne h _ _

theorem update_none (S : MonomialChart w l) (i : S.Index) (z : Ω) : update S i z none = centerCoordinateAt S i z := by
  unfold update; rfl

theorem eval_spec {ι : Type} (H : (MvPolynomial (Option ι) (valuationRing k w))[X]) (a : Option ι → Ω) (x : Ω) :
    (specialization H a).eval x = eval a x H := by
  rw [specialization, eval_map]; rfl

namespace ExpansionHypotheses
variable (h : ExpansionHypotheses S θ G Gt i w₀ θ₀ U')
include h

theorem param_le (j : S.Index) : w (S.parameter j) ≤ 1 := valuation_le_one S (parameter_mem S j)

theorem basePoint_lt : w S.x0 < 1 := S.x0_mem.2

theorem paramAt_le (o : Option S.Index) : w (translatedCoordinate S o) ≤ 1 := by
  cases o with
  | none => exact h.basePoint_lt.le
  | some j => exact h.param_le j

theorem remainder_eq : S.R = center w (Algebra.adjoin (valuationRing k w) (insert θ (Set.range (translatedCoordinate S)))) := by
  rw [h.std.2.2.2.2.2, MonomialChart.base, ← Algebra.adjoin_union, range_aeval_eq, Set.union_singleton]

theorem theta_mem : θ ∈ S.R := by
  rw [h.remainder_eq]; exact mem_center_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))

theorem theta_le : w θ ≤ 1 := valuation_le_one S h.theta_mem

theorem initialWeight_le : w w₀ ≤ 1 := by
  have hti := h.ti
  rcases valuation_cases S i w₀ with hn | hn <;> rw [hn] at hti
  · have : w (S.parameter i) = w w₀ := by
      rw [hti, show w₀ + w₀ * U' = w₀ * (1 + U') by ring, map_mul, w.map_one_add_of_lt h.U1, mul_one]
    rw [← this]; exact h.param_le i
  · have : w₀ = S.parameter i - U' := by rw [hti]; ring
    rw [this]
    exact (w.map_sub _ _).trans (max_le (h.param_le i) h.U1.le)

theorem valuation_le : w (valuationAt S i w₀) ≤ 1 := by
  rcases valuation_cases S i w₀ with hn | hn <;> rw [hn]
  · exact h.initialWeight_le
  · simp

theorem degree_lt : w (S.parameter i - w₀) < 1 := by
  rw [h.ti, add_sub_cancel_left, map_mul]
  calc w (valuationAt S i w₀) * w U' ≤ 1 * w U' := mul_le_mul_of_nonneg_right h.valuation_le (by positivity)
    _ < 1 := by rw [one_mul]; exact h.U1

theorem initialTheta_le : w θ₀ ≤ 1 := by
  have : θ₀ = θ - (θ - θ₀) := by ring
  rw [this]; exact (w.map_sub _ _).trans (max_le h.theta_le h.dθ.le)

theorem initialWeight_ne (ii : Fin S.r) (hi : i = Sum.inl ii) : w₀ ≠ 0 := by
  have hti := h.ti
  subst hi
  intro h0
  rw [h0] at hti
  simp only [valuationAt, Sum.elim_inl, zero_mul, add_zero] at hti
  exact coordinate_ne_zero S ii hti

theorem basePointAt_eq (ii : Fin S.r) (hi : i = Sum.inl ii) : centerCoordinateAt S i w₀ = S.x0 * (1 + U') := by
  have hw0 := h.initialWeight_ne ii hi
  have hti := h.ti
  subst hi
  have hx : S.x ii = w₀ * (1 + U') := by
    simp only [MonomialChart.parameter, valuationAt, Sum.elim_inl] at hti; rw [hti]; ring
  have hE : ∏ j ∈ Finset.univ.erase ii, S.x j ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => coordinate_ne_zero S j)
  have hP := S.prod_eq
  rw [← Finset.mul_prod_erase Finset.univ S.x (Finset.mem_univ ii), hx] at hP
  simp only [centerCoordinateAt, Sum.elim_inl]
  rw [← hP]
  field_simp

theorem basePointAt_norm : w (centerCoordinateAt S i w₀) = w S.x0 := by
  rcases i with ii | ii
  · rw [h.basePointAt_eq ii rfl, map_mul, w.map_one_add_of_lt h.U1, mul_one]
  · simp [centerCoordinateAt]

theorem basePointAt_sub : w (S.x0 - centerCoordinateAt S i w₀) < 1 := by
  rcases i with ii | ii
  · rw [h.basePointAt_eq ii rfl, show S.x0 - S.x0 * (1 + U') = -(S.x0 * U') by ring, Valuation.map_neg, map_mul]
    calc w S.x0 * w U' ≤ 1 * w U' := mul_le_mul_of_nonneg_right h.basePoint_lt.le (by positivity)
      _ < 1 := by rw [one_mul]; exact h.U1
  · simp [centerCoordinateAt]

theorem initialParam_le (o : Option S.Index) : w (update S i w₀ o) ≤ 1 := by
  cases o with
  | none => rw [update_none, h.basePointAt_norm]; exact h.basePoint_lt.le
  | some j =>
    by_cases hj : j = i
    · subst hj; rw [update_self]; exact h.initialWeight_le
    · rw [update_ne S w₀ hj]; exact h.param_le j

theorem param_sub_initialParam (o : Option S.Index) : w (translatedCoordinate S o - update S i w₀ o) < 1 := by
  cases o with
  | none => rw [update_none]; exact h.basePointAt_sub
  | some j =>
    by_cases hj : j = i
    · subst hj; rw [update_self]; exact h.degree_lt
    · rw [update_ne S w₀ hj]; show w (S.parameter j - S.parameter j) < 1
      rw [sub_self, map_zero]; exact zero_lt_one

theorem prod_update : (∏ j, update S i w₀ (some (Sum.inl j))) * centerCoordinateAt S i w₀ = algebraMap k Ω S.π ∧
    ∏ j, update S i w₀ (some (Sum.inl j)) ≠ 0 := by
  rcases i with ii | ii
  · have hw0 := h.initialWeight_ne ii rfl
    have hE : ∏ j ∈ Finset.univ.erase ii, S.x j ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => coordinate_ne_zero S j)
    have hp : ∏ j, update S (Sum.inl ii) w₀ (some (Sum.inl j)) = w₀ * ∏ j ∈ Finset.univ.erase ii, S.x j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ii), update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [update_ne S w₀ (fun e => (Finset.ne_of_mem_erase hj) (Sum.inl_injective e))]
      rfl
    rw [hp]
    refine ⟨?_, mul_ne_zero hw0 hE⟩
    simp only [centerCoordinateAt, Sum.elim_inl]
    field_simp
  · have hp : ∏ j, update S (Sum.inr ii) w₀ (some (Sum.inl j)) = ∏ j, S.x j := by
      apply Finset.prod_congr rfl
      intro j _
      rw [update_ne S w₀ (fun e => Sum.inl_ne_inr e)]
      rfl
    rw [hp]
    refine ⟨?_, Finset.prod_ne_zero_iff.2 (fun j _ => coordinate_ne_zero S j)⟩
    simp only [centerCoordinateAt, Sum.elim_inr]
    rw [mul_comm]; exact S.prod_eq

theorem spec_update {H1 H2 : (MvPolynomial (Option S.Index) (valuationRing k w))[X]} (e : specialization H1 (translatedCoordinate S) = specialization H2 (translatedCoordinate S)) :
    specialization H1 (update S i w₀) = specialization H2 (update S i w₀) :=
  map_eq_of_spec S h.indep (update S i w₀) (by rw [mul_comm, update_none]; exact h.prod_update.1) h.prod_update.2 e

theorem exists_factor : ∃ Gm : (MvPolynomial (Option S.Index) (valuationRing k w))[X], specialization Gm (translatedCoordinate S) = G ∧ Gm.Monic := by
  have hl : G ∈ Polynomial.lifts (MvPolynomial.aeval (R := valuationRing k w) (translatedCoordinate S)).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨c, hc⟩ := chartRingHom_surjective S (h.std.2.1 n)
    exact ⟨c, hc⟩
  obtain ⟨Gm, hmap, -, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl h.std.1
  exact ⟨Gm, hmap, hmon⟩

noncomputable def multiplicativeGroup : (MvPolynomial (Option S.Index) (valuationRing k w))[X] := Classical.choose h.exists_factor

theorem factor_spec : specialization h.multiplicativeGroup (translatedCoordinate S) = G := (Classical.choose_spec h.exists_factor).1

theorem factor_monic : h.multiplicativeGroup.Monic := (Classical.choose_spec h.exists_factor).2

theorem isClose (H : (MvPolynomial (Option S.Index) (valuationRing k w))[X]) :
    w (eval (translatedCoordinate S) θ H - eval (update S i w₀) θ₀ H) < 1 :=
  eval_close integralAlgebra (fun _ hx => hx) (fun o => h.paramAt_le o) (fun o => h.initialParam_le o) h.theta_le h.initialTheta_le
    h.param_sub_initialParam h.dθ H

theorem close_eq {H : (MvPolynomial (Option S.Index) (valuationRing k w))[X]} (h1 : w (eval (translatedCoordinate S) θ H) = 1) :
    w (eval (update S i w₀) θ₀ H) = 1 := by
  rw [← h1]; apply w.map_eq_of_sub_lt
  rw [← Valuation.map_neg, neg_sub, h1]; exact h.isClose H

theorem isRoot : eval (translatedCoordinate S) θ h.multiplicativeGroup = 0 := by rw [← eval_spec, h.factor_spec]; exact h.std.2.2.2.1

theorem isRoot_zero : eval (update S i w₀) θ₀ h.multiplicativeGroup = 0 := by
  rw [← eval_spec, h.spec_update (h.factor_spec.trans h.hGt.symm)]; exact h.root0

theorem derivative_spec : w (eval (translatedCoordinate S) θ (derivative h.multiplicativeGroup)) = 1 := by
  have e : specialization (derivative h.multiplicativeGroup) (translatedCoordinate S) = derivative G := by
    show (derivative h.multiplicativeGroup).map (MvPolynomial.aeval (translatedCoordinate S)).toRingHom = _
    rw [← Polynomial.derivative_map]; exact congrArg derivative h.factor_spec
  rw [← eval_spec, e]; exact h.std.2.2.2.2.1

end ExpansionHypotheses
end

end BinomialSeriesExpansion
end Desingularization.SemistableReduction.RegularModels.ChartExpansion
