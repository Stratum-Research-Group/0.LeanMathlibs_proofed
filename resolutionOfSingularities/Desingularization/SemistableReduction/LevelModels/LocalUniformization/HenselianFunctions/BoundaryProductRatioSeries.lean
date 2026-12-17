import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoordinateRingInclusion
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.RatioSeriesCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L}

theorem ringHom_eval_eq_eval_map {R : Type u} [CommRing R] (φ : R →+* Ω) (Q : Polynomial R) (x : R) :
    φ (Q.eval x) = (Q.map φ).eval (φ x) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

noncomputable def polyOverSubring (A : FormalFlow L) : Polynomial (axisSubalgebra A) :=
  A.G.map (MvPolynomial.aeval fun o : Option (Fin A.D) => o.elim (xZero A) (coordinate A)).toRingHom

theorem polyOverSubring_map : (polyOverSubring A).map (axisRingInclusion A).toRingHom =
    A.G.map (MvPolynomial.aeval fun o : Option (Fin A.D) => o.elim ((A.x0 : L) : Ω) fun i => ((A.tt i : L) : Ω)).toRingHom := by
  rw [polyOverSubring, Polynomial.map_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro o; cases o <;> simp [axisRingInclusion_apply, coordinate, xZero]

theorem polyOverSubring_eval_theta : (polyOverSubring A).eval (theta A) = 0 := by
  apply axisRingInclusion_injective A
  have h := ringHom_eval_eq_eval_map (axisRingInclusion A).toRingHom (polyOverSubring A) (theta A)
  rw [polyOverSubring_map] at h
  rw [map_zero]
  refine h.trans ?_
  exact A.G_root

theorem norm_derivative_polyOverSubring_eval_theta : ‖axisRingInclusion A ((derivative (polyOverSubring A)).eval (theta A))‖ = 1 := by
  have h := ringHom_eval_eq_eval_map (axisRingInclusion A).toRingHom (derivative (polyOverSubring A)) (theta A)
  rw [← Polynomial.derivative_map, polyOverSubring_map] at h
  have h' : axisRingInclusion A ((derivative (polyOverSubring A)).eval (theta A)) = _ := h
  rw [h']
  exact A.G_unit

theorem ringHom_theta_eq_of_norm_sub_lt_one (ψ₁ ψ₂ : axisSubalgebra A →+* Ω) (hk : ∀ c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω), ψ₁ (algebraMap _ _ c) = ψ₂ (algebraMap _ _ c))
    (hx : ψ₁ (xZero A) = ψ₂ (xZero A)) (ht : ∀ i, ψ₁ (coordinate A i) = ψ₂ (coordinate A i)) (hb : ∀ f, ‖ψ₁ f‖ ≤ 1) (hb2 : ‖ψ₂ (theta A)‖ ≤ 1)
    (hn : ‖ψ₂ (theta A) - ψ₁ (theta A)‖ < 1) : ψ₁ (theta A) = ψ₂ (theta A) := by
  have hA : ∀ q : MvPolynomial (Option (Fin A.D)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)),
      ψ₁ (MvPolynomial.aeval (fun o : Option (Fin A.D) => o.elim (xZero A) (coordinate A)) q) =
        ψ₂ (MvPolynomial.aeval (fun o : Option (Fin A.D) => o.elim (xZero A) (coordinate A)) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact hk c
    | add p q h1 h2 =>
      let v := fun o : Option (Fin A.D) => o.elim (xZero A) (coordinate A)
      have hadd : MvPolynomial.aeval v (p + q) = MvPolynomial.aeval v p + MvPolynomial.aeval v q :=
        (MvPolynomial.aeval v).toRingHom.map_add p q
      rw [hadd, RingHom.map_add, RingHom.map_add, h1, h2]
    | mul_X p o h =>
      rw [map_mul, map_mul, map_mul, h, MvPolynomial.aeval_X]
      cases o with
      | none => exact congrArg _ hx
      | some i => exact congrArg _ (ht i)
  have hcoef : (polyOverSubring A).map ψ₁ = (polyOverSubring A).map ψ₂ := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map, polyOverSubring, Polynomial.coeff_map]
    exact hA _
  have h1 : ((polyOverSubring A).map ψ₁).eval (ψ₁ (theta A)) = 0 := by rw [← ringHom_eval_eq_eval_map, polyOverSubring_eval_theta, map_zero]
  have h2 : ((polyOverSubring A).map ψ₁).eval (ψ₂ (theta A)) = 0 := by rw [hcoef, ← ringHom_eval_eq_eval_map, polyOverSubring_eval_theta, map_zero]
  have hc : ∀ i, ‖((polyOverSubring A).map ψ₁).coeff i‖ ≤ 1 := fun i => by rw [Polynomial.coeff_map]; exact hb _
  set u := (derivative (polyOverSubring A)).eval (theta A) with hu
  have hu1 : ‖axisRingInclusion A u‖ = 1 := norm_derivative_polyOverSubring_eval_theta
  have hu0 : axisRingInclusion A u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu1; exact zero_ne_one hu1
  have hinv : (axisRingInclusion A u)⁻¹ ∈ A.Sg := inv_mem_axisRing_of_norm_eq_one A u.2 hu1
  let ui : axisSubalgebra A := ⟨(u : L)⁻¹, by
    show (((u : L)⁻¹ : L) : Ω) ∈ A.Sg
    rw [IntermediateField.coe_inv]; exact hinv⟩
  have huu : u * ui = 1 := by
    apply axisRingInclusion_injective A
    rw [map_mul, map_one]
    show axisRingInclusion A u * (axisRingInclusion A u)⁻¹ = 1
    exact mul_inv_cancel₀ hu0
  have hd : ‖(derivative ((polyOverSubring A).map ψ₁)).eval (ψ₁ (theta A))‖ = 1 := by
    rw [Polynomial.derivative_map, ← ringHom_eval_eq_eval_map, ← hu]
    have e := congrArg (fun x => ‖x‖) (congrArg ψ₁ huu)
    simp only [map_mul, map_one, norm_mul, norm_one] at e
    refine le_antisymm (hb u) ?_
    calc (1 : ℝ) = ‖ψ₁ u‖ * ‖ψ₁ ui‖ := e.symm
      _ ≤ ‖ψ₁ u‖ * 1 := by gcongr; exact hb ui
      _ = ‖ψ₁ u‖ := mul_one _
  exact (eq_of_eval_eq_zero_of_norm_sub_lt_one hc (hb _) hb2 h1 h2 hd hn).symm

def MovesByPolynomialFactor (A : FormalFlow L) (f : L) : Prop :=
  (∃ d, ∀ e, d < e → PowerSeries.coeff e (A.τ f) = 0) ∧ ∀ e, seriesCoeff A.τ e f / (f : Ω) ∈ A.Sg

theorem movesByPolynomialFactor_one : MovesByPolynomialFactor A 1 := by
  refine ⟨⟨0, fun e he => by rw [map_one, PowerSeries.coeff_one, if_neg (by omega)]⟩, fun e => ?_⟩
  by_cases he : e = 0 <;> simp [seriesCoeff, PowerSeries.coeff_one, he, A.Sg.one_mem, A.Sg.zero_mem]

theorem movesByPolynomialFactor_mul {f g : L} (hf : MovesByPolynomialFactor A f) (hg : MovesByPolynomialFactor A g) : MovesByPolynomialFactor A (f * g) := by
  obtain ⟨⟨d1, h1⟩, hf2⟩ := hf
  obtain ⟨⟨d2, h2⟩, hg2⟩ := hg
  refine ⟨⟨d1 + d2, fun e he => ?_⟩, fun e => ?_⟩
  · rw [map_mul, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h : d1 < p.1
    · rw [h1 _ h, zero_mul]
    · rw [h2 p.2 (by omega), mul_zero]
  · have : seriesCoeff A.τ e (f * g) / ((f * g : L) : Ω) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, (seriesCoeff A.τ p.1 f / (f : Ω)) * (seriesCoeff A.τ p.2 g / (g : Ω)) := by
      unfold seriesCoeff
      rw [map_mul, PowerSeries.coeff_mul]
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => mul_div_mul_comm _ _ _ _
    rw [this]
    exact Subalgebra.sum_mem _ fun p _ => mul_mem (hf2 _) (hg2 _)

theorem movesByPolynomialFactor_coord (i : Fin A.r) : MovesByPolynomialFactor A (A.tt (A.bd i)) := by
  obtain ⟨d, hd⟩ := A.poly (A.bd i)
  exact ⟨⟨d, fun e he => by have h := hd e he; unfold seriesCoeff at h; exact_mod_cast h⟩, A.ax0 i⟩

variable (A) in
noncomputable def boundaryProduct : axisSubalgebra A := ∏ i, coordinate A (A.bd i)

theorem coe_boundaryProduct : ((boundaryProduct A : axisSubalgebra A) : L) = ∏ i, A.tt (A.bd i) := by
  simp [boundaryProduct, coordinate]

theorem movesByPolynomialFactor_boundaryProduct : MovesByPolynomialFactor A (boundaryProduct A : L) := by
  rw [coe_boundaryProduct]
  exact Finset.prod_induction _ (MovesByPolynomialFactor A) (fun _ _ => movesByPolynomialFactor_mul) movesByPolynomialFactor_one fun i _ => movesByPolynomialFactor_coord i

theorem complementCoord_mul_boundaryProduct : A.x0 * (boundaryProduct A : L) = algebraMap k L A.ϖ := by rw [coe_boundaryProduct, A.prod_eq]

theorem coe_boundaryProduct_ne_zero : ((boundaryProduct A : axisSubalgebra A) : L) ≠ 0 := fun h => by
  have := complementCoord_mul_boundaryProduct (A := A)
  rw [h, mul_zero] at this
  exact A.ϖ_ne ((map_eq_zero _).1 this.symm)

section
variable (A) (C : ValuationChart (normValuation Ω) L) (hS : (A.Sg : Set Ω) ⊆ C.R)

include hS in
theorem coeff_toPowerSeries_div_boundaryProduct_mem_chartSubring (e : ℕ) : (PowerSeries.coeff e (A.τ (boundaryProduct A : L)) / (boundaryProduct A : L) : L) ∈ chartSubring C := by
  show ((PowerSeries.coeff e (A.τ (boundaryProduct A : L)) / (boundaryProduct A : L) : L) : Ω) ∈ C.R
  rw [IntermediateField.coe_div]
  exact hS ((movesByPolynomialFactor_boundaryProduct (A := A)).2 e)

noncomputable def ratioCoeff (e : ℕ) : chartSubring C := ⟨_, coeff_toPowerSeries_div_boundaryProduct_mem_chartSubring A C hS e⟩

theorem coe_ratioCoeff (e : ℕ) : ((ratioCoeff A C hS e : chartSubring C) : L) = PowerSeries.coeff e (A.τ (boundaryProduct A : L)) / (boundaryProduct A : L) := rfl

theorem axisCoeff_boundaryProduct (e : ℕ) : axisCoeff A C hS (boundaryProduct A) e = axisCoeff A C hS (boundaryProduct A) 0 * ratioCoeff A C hS e := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, coe_axisCoeff_zero_eq_self, coe_ratioCoeff, coe_axisCoeff, mul_div_cancel₀ _ coe_boundaryProduct_ne_zero]

theorem ratioCoeff_zero : ratioCoeff A C hS 0 = 1 := by
  apply Subtype.ext
  rw [coe_ratioCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0, div_self coe_boundaryProduct_ne_zero]; rfl

theorem exists_ratioCoeff_eq_zero_of_lt : ∃ d, ∀ e, d < e → ratioCoeff A C hS e = 0 := by
  obtain ⟨d, hd⟩ := (movesByPolynomialFactor_boundaryProduct (A := A)).1
  exact ⟨d, fun e he => Subtype.ext (by rw [coe_ratioCoeff, hd e he, zero_div]; rfl)⟩

open Finset in
theorem sum_antidiagonal_axisCoeff_xZero_mul_ratioCoeff (e : ℕ) : ∑ p ∈ antidiagonal e, axisCoeff A C hS (xZero A) p.1 * ratioCoeff A C hS p.2 =
    if e = 0 then axisCoeff A C hS (xZero A) 0 else 0 := by
  have hu : ((boundaryProduct A : axisSubalgebra A) : L) ≠ 0 := coe_boundaryProduct_ne_zero
  have h1 : A.τ A.x0 * A.τ (boundaryProduct A : L) = PowerSeries.C (A.x0 * (boundaryProduct A : L)) := by
    rw [← map_mul, complementCoord_mul_boundaryProduct, A.τ.commutes, PowerSeries.algebraMap_apply]
  have h2 := congrArg (PowerSeries.coeff e) h1
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_C] at h2
  apply Subtype.ext
  apply mul_right_cancel₀ hu
  calc ((∑ p ∈ antidiagonal e, axisCoeff A C hS (xZero A) p.1 * ratioCoeff A C hS p.2 : chartSubring C) : L) * (boundaryProduct A : L)
      = ∑ p ∈ antidiagonal e, PowerSeries.coeff p.1 (A.τ A.x0) * PowerSeries.coeff p.2 (A.τ (boundaryProduct A : L)) := by
        rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [MulMemClass.coe_mul, coe_axisCoeff, coe_ratioCoeff, mul_assoc, div_mul_cancel₀ _ hu]; rfl
    _ = if e = 0 then A.x0 * (boundaryProduct A : L) else 0 := h2
    _ = _ := by
        split_ifs with he
        · rw [coe_axisCoeff_zero_eq_self]; rfl
        · simp

variable {π₂ : chartSubring C →+* Ω} {ζ : Ω} (hπ : ∀ x, ‖π₂ x‖ ≤ 1) (hζ : ‖ζ‖ < 1)
include hπ hζ

theorem axisSeriesRingHom_xZero_mul_tsum_ratioCoeff [CompleteSpace Ω] :
    axisSeriesRingHom A C hS hπ hζ (xZero A) * ∑' e, π₂ (ratioCoeff A C hS e) * ζ ^ e = π₂ (axisCoeff A C hS (xZero A) 0) := by
  rw [axisSeriesRingHom_apply, ← tsum_sum_antidiagonal_mul_pow_eq_mul (fun e => hπ _) (fun e => hπ _) hζ]
  simp_rw [← map_mul, ← map_sum, sum_antidiagonal_axisCoeff_xZero_mul_ratioCoeff]
  rw [tsum_eq_single 0 (fun e he => by rw [if_neg he, map_zero, zero_mul])]
  simp

theorem tsum_ratioCoeff_mul_pow_ne_zero [CompleteSpace Ω] : ∑' e, π₂ (ratioCoeff A C hS e) * ζ ^ e ≠ 0 := fun h0 => by
  have h := norm_tsum_mul_pow_sub_coeff_zero_lt_one (a := fun e => π₂ (ratioCoeff A C hS e)) (fun e => hπ _) hζ
  rw [h0, ratioCoeff_zero, map_one, zero_sub, norm_neg, norm_one] at h
  exact lt_irrefl _ h
end

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.RatioSeriesCoefficients
