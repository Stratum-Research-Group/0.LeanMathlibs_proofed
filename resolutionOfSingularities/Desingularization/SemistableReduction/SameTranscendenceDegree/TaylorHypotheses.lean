import Desingularization.SemistableReduction.SameTranscendenceDegree.EvalLiftCondition
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
namespace TaylorExpansion
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section

theorem mem_centerSubalgebra_of_mem {B : Subalgebra k Ω} {g : Ω} (hg : g ∈ B) : g ∈ localizationAtCenterSubalgebra w B :=
  ⟨g, hg, 1, B.one_mem, map_one w, (div_one g).symm⟩

theorem centerSubalgebra_mono {B B' : Subalgebra k Ω} (h : B ≤ B') : localizationAtCenterSubalgebra w B ≤ localizationAtCenterSubalgebra w B' := by
  rintro _ ⟨g, hg, h', hh, h1, rfl⟩
  exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem valuation_le_one_of_mem_centerSubalgebra {B : Subalgebra k Ω} (hB : ∀ f ∈ B, w f ≤ 1) {x : Ω} (hx : x ∈ localizationAtCenterSubalgebra w B) : w x ≤ 1 := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  rw [map_div₀, h1, div_one]; exact hB g hg

theorem inv_mem_centerSubalgebra_of_valuation_eq_one {B : Subalgebra k Ω} {x : Ω} (hx : x ∈ localizationAtCenterSubalgebra w B) (h1 : w x = 1) : x⁻¹ ∈ localizationAtCenterSubalgebra w B := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hx
  have hg1 : w g = 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
  exact ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩

theorem centerSubalgebra_isUnit_of_valuation_eq_one {B : Subalgebra k Ω} (x : localizationAtCenterSubalgebra w B) (h1 : w (x : Ω) = 1) : IsUnit x := by
  have hx0 : (x : Ω) ≠ 0 := by intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
  refine isUnit_iff_exists_inv.2 ⟨⟨(x : Ω)⁻¹, inv_mem_centerSubalgebra_of_valuation_eq_one x.2 h1⟩, ?_⟩
  apply Subtype.ext
  simp [hx0]

theorem valuation_le_one_of_mem_adjoin (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {s : Set Ω} (hs : ∀ x ∈ s, w x ≤ 1) :
    ∀ x ∈ Algebra.adjoin k s, w x ≤ 1 := fun x hx =>
  (Algebra.adjoin_le (S := valuationSubalgebra hw) (fun y hy => hs y hy)) hx

end

section
variable {l : IntermediateField k Ω} {S : MonomialChart w l} {θ : Ω} {G : (MvPolynomial S.CoordinateIndex k)[X]} {i : S.CoordinateIndex}
  {w₀ θ₀ U' : Ω}

structure TaylorHypotheses (S : MonomialChart w l) (θ : Ω) (G : (MvPolynomial S.CoordinateIndex k)[X]) (i : S.CoordinateIndex) (w₀ θ₀ U' : Ω) :
    Prop where
  indep : AlgebraicIndependent k S.coordinates
  std : S.IsStandardEtale θ G
  ti : S.coordinates i = w₀ + boundaryScaleAt S i w₀ * U'
  U1 : w U' < 1
  root0 : (specializeCoeffs G (updateCoord S i w₀)).eval θ₀ = 0
  dθ : w (θ - θ₀) < 1

theorem boundaryScaleAt_eq_or_eq_one (S : MonomialChart w l) (i : S.CoordinateIndex) (z : Ω) : boundaryScaleAt S i z = z ∨ boundaryScaleAt S i z = 1 := by
  rcases i with i | i <;> simp [boundaryScaleAt]

theorem updateCoord_self (S : MonomialChart w l) (i : S.CoordinateIndex) (z : Ω) : updateCoord S i z i = z := by
  unfold updateCoord; exact Function.update_self _ _ _

theorem updateCoord_of_ne (S : MonomialChart w l) {i j : S.CoordinateIndex} (z : Ω) (h : j ≠ i) : updateCoord S i z j = S.coordinates j := by
  unfold updateCoord; exact Function.update_of_ne h _ _

theorem eval_specializeCoeffs {ι : Type} (H : (MvPolynomial ι k)[X]) (a : ι → Ω) (x : Ω) :
    (specializeCoeffs H a).eval x = evalPoint a x H := by
  rw [specializeCoeffs, eval_map]; rfl

namespace TaylorHypotheses
variable (h : TaylorHypotheses S θ G i w₀ θ₀ U')
include h

theorem valuation_coordinates_le_one (j : S.CoordinateIndex) : w (S.coordinates j) ≤ 1 := S.valuation_le_one (S.coordinates_mem j)

theorem root_mem_localRing : θ ∈ S.R := by
  rw [h.std.2.2.2.2]; exact mem_centerSubalgebra_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))

theorem valuation_root_le_one : w θ ≤ 1 := S.valuation_le_one h.root_mem_localRing

theorem valuation_replacementCoord_le_one : w w₀ ≤ 1 := by
  have hti := h.ti
  rcases boundaryScaleAt_eq_or_eq_one S i w₀ with hn | hn <;> rw [hn] at hti
  · have : w (S.coordinates i) = w w₀ := by
      rw [hti, show w₀ + w₀ * U' = w₀ * (1 + U') by ring, map_mul, w.map_one_add_of_lt h.U1, mul_one]
    rw [← this]; exact h.valuation_coordinates_le_one i
  · have : w₀ = S.coordinates i - U' := by rw [hti]; ring
    rw [this]
    exact (w.map_sub _ _).trans (max_le (h.valuation_coordinates_le_one i) h.U1.le)

theorem valuation_boundaryScaleAt_le_one : w (boundaryScaleAt S i w₀) ≤ 1 := by
  rcases boundaryScaleAt_eq_or_eq_one S i w₀ with hn | hn <;> rw [hn]
  · exact h.valuation_replacementCoord_le_one
  · simp

theorem valuation_coordinates_sub_lt_one : w (S.coordinates i - w₀) < 1 := by
  rw [h.ti, add_sub_cancel_left, map_mul]
  calc w (boundaryScaleAt S i w₀) * w U' ≤ 1 * w U' := mul_le_mul_of_nonneg_right h.valuation_boundaryScaleAt_le_one (by positivity)
    _ < 1 := by rw [one_mul]; exact h.U1

theorem valuation_updatedRoot_le_one : w θ₀ ≤ 1 := by
  have : θ₀ = θ - (θ - θ₀) := by ring
  rw [this]; exact (w.map_sub _ _).trans (max_le h.valuation_root_le_one h.dθ.le)

theorem valuation_updateCoord_le_one (j : S.CoordinateIndex) : w (updateCoord S i w₀ j) ≤ 1 := by
  by_cases hj : j = i
  · subst hj; rw [updateCoord_self]; exact h.valuation_replacementCoord_le_one
  · rw [updateCoord_of_ne S w₀ hj]; exact h.valuation_coordinates_le_one j

theorem valuation_coordinates_sub_updateCoord_lt_one (j : S.CoordinateIndex) : w (S.coordinates j - updateCoord S i w₀ j) < 1 := by
  by_cases hj : j = i
  · subst hj; rw [updateCoord_self]; exact h.valuation_coordinates_sub_lt_one
  · rw [updateCoord_of_ne S w₀ hj, sub_self, map_zero]; exact zero_lt_one

theorem valuation_evalPoint_sub_updateCoord_lt_one (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (H : (MvPolynomial S.CoordinateIndex k)[X]) :
    w (evalPoint S.coordinates θ H - evalPoint (updateCoord S i w₀) θ₀ H) < 1 :=
  valuation_evalPoint_sub_lt_one (valuationSubalgebra hw) (fun _ hx => hx) (fun j => h.valuation_coordinates_le_one j) (fun j => h.valuation_updateCoord_le_one j) h.valuation_root_le_one h.valuation_updatedRoot_le_one
    h.valuation_coordinates_sub_updateCoord_lt_one h.dθ H

theorem valuation_evalPoint_updateCoord_eq_one (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {H : (MvPolynomial S.CoordinateIndex k)[X]} (h1 : w (evalPoint S.coordinates θ H) = 1) :
    w (evalPoint (updateCoord S i w₀) θ₀ H) = 1 := by
  rw [← h1]; apply w.map_eq_of_sub_lt
  rw [← Valuation.map_neg, neg_sub, h1]; exact h.valuation_evalPoint_sub_updateCoord_lt_one hw H

theorem evalPoint_eq_zero : evalPoint S.coordinates θ G = 0 := by rw [← eval_specializeCoeffs]; exact h.std.2.2.1

theorem evalPoint_updateCoord_eq_zero : evalPoint (updateCoord S i w₀) θ₀ G = 0 := by rw [← eval_specializeCoeffs]; exact h.root0

theorem valuation_evalPoint_derivative_eq_one : w (evalPoint S.coordinates θ (derivative G)) = 1 := by
  have := h.std.2.2.2.1
  rw [Polynomial.derivative_map] at this
  rw [← eval_specializeCoeffs]; exact this

end TaylorHypotheses
end

end TaylorExpansion
end Desingularization.SemistableReduction.GoodCharts
