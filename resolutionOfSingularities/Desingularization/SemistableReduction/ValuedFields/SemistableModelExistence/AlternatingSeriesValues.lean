import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ExtendedParameterRing
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace BinomialSeriesExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {l : IntermediateField k Ω} {S : MonomialChart w l} {θ : Ω} {G : Polynomial Ω}
  {Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X]} {i : S.Index} {w₀ θ₀ U' : Ω}

noncomputable def uValue (S : MonomialChart w l) (i : S.Index) (θ w₀ θ₀ U' : Ω) : parameterRing S i θ w₀ θ₀ U' := ⟨U', unit_mem_extendedRing⟩

noncomputable def thetaValue (S : MonomialChart w l) (i : S.Index) (θ w₀ θ₀ U' : Ω) : parameterRing S i θ w₀ θ₀ U' := ⟨θ, theta_mem_extendedRing⟩

noncomputable def wBaseValue (S : MonomialChart w l) (i : S.Index) (θ w₀ θ₀ U' : Ω) : parameterRing S i θ w₀ θ₀ U' := ⟨w₀, w_zero_mem_extendedRing⟩

noncomputable def tBaseValue (S : MonomialChart w l) (i : S.Index) (θ w₀ θ₀ U' : Ω) (o : Option S.Index) : parameterRing S i θ w₀ θ₀ U' :=
  ⟨update S i w₀ o, t_zero_mem_extendedRing o⟩

noncomputable def boundConstant (S : MonomialChart w l) (i : S.Index) (θ w₀ θ₀ U' : Ω) :
    PowerSeries (substitution S i w₀ θ₀) →ₐ[valuationRing k w] PowerSeries (parameterRing S i θ w₀ θ₀ U') :=
  PowerSeries.mapAlgHom (Subalgebra.inclusion baseSubring_le_extendedRing)

theorem mapSeries_eval (F : PowerSeries (substitution S i w₀ θ₀)) (H : (MvPolynomial (Option S.Index) (valuationRing k w))[X]) :
    boundConstant S i θ w₀ θ₀ U' (eval (powerSeries S i w₀ θ₀) F H) =
      eval (fun o => boundConstant S i θ w₀ θ₀ U' (powerSeries S i w₀ θ₀ o)) (boundConstant S i θ w₀ θ₀ U' F) H :=
  algHom_map_eval (boundConstant S i θ w₀ θ₀ U') _ F H

theorem one_add_X_mul_alternatingSeries {T : Type*} [CommRing T] :
    (1 + PowerSeries.X : PowerSeries T) * PowerSeries.mk (fun n => (-1 : T) ^ n) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), pow_succ]
    ring

theorem map_alternatingSeries {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') :
    PowerSeries.map f (PowerSeries.mk (fun n => (-1 : T) ^ n)) = PowerSeries.mk (fun n => (-1 : T') ^ n) := by
  ext n; simp [PowerSeries.coeff_map]

theorem t_mul_x_mem (S : MonomialChart w l) (o : Option S.Index) : translatedCoordinate S o ∈ S.R := by
  rcases o with _ | j
  · exact S.x0_mem.1
  · exact parameter_mem S j

namespace ExpansionHypotheses
variable (h : ExpansionHypotheses S θ G Gt i w₀ θ₀ U')
include h

noncomputable def tValue (o : Option S.Index) : parameterRing S i θ w₀ θ₀ U' := ⟨translatedCoordinate S o, h.ring_le_extendedRing (t_mul_x_mem S o)⟩

theorem coe_eval_t (x : parameterRing S i θ w₀ θ₀ U') (H : (MvPolynomial (Option S.Index) (valuationRing k w))[X]) :
    ((eval h.tValue x H : parameterRing S i θ w₀ θ₀ U') : Ω) = eval (translatedCoordinate S) (x : Ω) H :=
  map_eval ((parameterRing S i θ w₀ θ₀ U').val : parameterRing S i θ w₀ θ₀ U' →+* Ω) (fun c => (parameterRing S i θ w₀ θ₀ U').val.commutes c)
    h.tValue x H

theorem residue_t (N : ℕ) (o : Option S.Index) :
    Closure N (uValue S i θ w₀ θ₀ U') (h.tValue o) (boundConstant S i θ w₀ θ₀ U' (powerSeries S i w₀ θ₀ o)) := by
  rcases o with _ | j
  · rcases i with ii | ii
    · have h1 : w (1 + U') = 1 := w.map_one_add_of_lt h.U1
      have h0 : (1 + U') ≠ 0 := by intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
      let v1 : parameterRing S (Sum.inl ii) θ w₀ θ₀ U' :=
        ⟨(1 + U')⁻¹, center_inv_mem (AddMemClass.add_mem (one_mem _) unit_mem_extendedRing) h1⟩
      have hv : (1 + uValue S (Sum.inl ii) θ w₀ θ₀ U') * v1 = 1 :=
        Subtype.ext (by simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_one, uValue, v1]; exact mul_inv_cancel₀ h0)
      have c1 : Closure N (uValue S (Sum.inl ii) θ w₀ θ₀ U') (1 + uValue S (Sum.inl ii) θ w₀ θ₀ U') (1 + PowerSeries.X) := by
        have := polynomial_mem N (uValue S (Sum.inl ii) θ w₀ θ₀ U') (1 + Polynomial.X)
        simpa using this
      have c2 := inv_mem c1 hv one_add_X_mul_alternatingSeries
      have c3 := mul_mem (polynomial_mem N (uValue S (Sum.inl ii) θ w₀ θ₀ U') (Polynomial.C (tBaseValue S (Sum.inl ii) θ w₀ θ₀ U' none))) c2
      convert c3 using 1
      · apply Subtype.ext
        simp only [Subalgebra.coe_mul, Polynomial.eval_C, tValue, tBaseValue, v1]
        rw [update_none, h.basePointAt_eq ii rfl]
        show S.x0 = S.x0 * (1 + U') * (1 + U')⁻¹
        rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
      · rw [Polynomial.coe_C]
        simp only [powerSeries, Option.elim_none, boundConstant, map_mul, PowerSeries.mapAlgHom_apply, PowerSeries.map_C, Sum.isLeft_inl,
          ↓reduceIte, map_alternatingSeries]
        all_goals rfl
    · have := polynomial_mem N (uValue S (Sum.inr ii) θ w₀ θ₀ U') (Polynomial.C (h.tValue none))
      convert this using 1
      · simp
      · rw [Polynomial.coe_C]
        simp only [powerSeries, Option.elim_none, boundConstant, map_mul, map_one, mul_one, PowerSeries.mapAlgHom_apply, PowerSeries.map_C,
          Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte]
        all_goals rfl
  · by_cases hj : j = i
    · subst hj
      have := polynomial_mem N (uValue S j θ w₀ θ₀ U') (Polynomial.C (wBaseValue S j θ w₀ θ₀ U') +
        Polynomial.C (⟨valuationAt S j w₀, nu_mem_extendedRing⟩ : parameterRing S j θ w₀ θ₀ U') * Polynomial.X)
      convert this using 1
      · apply Subtype.ext
        simp [tValue, translatedCoordinate, uValue, wBaseValue, h.ti]
      · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X]
        simp only [powerSeries, Option.elim_some, boundConstant]
        rw [if_pos trivial]
        simp only [map_add, map_mul, PowerSeries.mapAlgHom_apply, PowerSeries.map_C, PowerSeries.map_X]
        congr 2
        apply Subtype.ext
        simp [constantCoeff, wBaseValue, update_self]
    · have := polynomial_mem N (uValue S i θ w₀ θ₀ U') (Polynomial.C (h.tValue (some j)))
      convert this using 1
      · simp
      · rw [Polynomial.coe_C]
        simp only [powerSeries, Option.elim_some, boundConstant, if_neg hj, add_zero, PowerSeries.mapAlgHom_apply, PowerSeries.map_C]
        congr 1
        apply Subtype.ext
        simp [constantCoeff, tValue, translatedCoordinate, update_ne S w₀ hj]

end ExpansionHypotheses

end BinomialSeriesExpansion
end Desingularization.SemistableReduction.RegularModels.ChartExpansion
