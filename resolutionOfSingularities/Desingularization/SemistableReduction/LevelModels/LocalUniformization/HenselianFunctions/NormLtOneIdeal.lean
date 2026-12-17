import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselRoots
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussTupleIntegrallyClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace LocalHenselianPoints
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem coe_normValuation (x : Ω) : ((normValuation Ω x : ℝ≥0) : ℝ) = ‖x‖ := rfl

theorem normValuation_lt_one_iff {x : Ω} : normValuation Ω x < 1 ↔ ‖x‖ < 1 := by
  rw [← NNReal.coe_lt_coe, coe_normValuation, NNReal.coe_one]

theorem normValuation_le_one_iff {x : Ω} : normValuation Ω x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_normValuation, NNReal.coe_one]

theorem normValuation_eq_one_iff {x : Ω} : normValuation Ω x = 1 ↔ ‖x‖ = 1 := by
  rw [← NNReal.coe_inj, coe_normValuation, NNReal.coe_one]

theorem norm_le_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ ≤ 1) (h : ‖y - x‖ < 1) : ‖y‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (y - x) x
  rw [sub_add_cancel] at this
  exact this.trans (max_le h.le hx)

theorem norm_lt_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ < 1) (h : ‖y - x‖ < 1) : ‖y‖ < 1 := by
  have := IsUltrametricDist.norm_add_le_max (y - x) x
  rw [sub_add_cancel] at this
  exact lt_of_le_of_lt this (max_lt h hx)

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ = 1) (h : ‖y - x‖ < 1) : ‖y‖ = 1 := by
  refine le_antisymm (norm_le_one_of_norm_sub_lt_one hx.le h) ?_
  by_contra hy
  push Not at hy
  have := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel, norm_sub_rev] at this
  have := lt_of_le_of_lt this (max_lt h hy)
  rw [hx] at this
  exact lt_irrefl _ this

abbrev normLtOneIdeal (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : Ideal R := Ideal.span {f : R | ‖(f : Ω)‖ < 1}

theorem mem_normLtOneIdeal {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {a : R} (ha : ‖(a : Ω)‖ < 1) : a ∈ normLtOneIdeal R :=
  Ideal.subset_span ha

theorem norm_lt_one_of_mem_normLtOneIdeal {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (π : R →+* Ω) (h1 : ∀ f, ‖π f‖ ≤ 1)
    (h2 : ∀ f : R, ‖(f : Ω)‖ < 1 → ‖π f‖ < 1) {a : R} (ha : a ∈ normLtOneIdeal R) : ‖π a‖ < 1 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact h2 x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul r x _ hx =>
    rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (h1 r)) hx

theorem isAdmissiblePoint_of_norm_le_one {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (π : R →+* Ω) (h1 : ∀ f, ‖π f‖ ≤ 1)
    (h2 : ∀ f : R, ‖(f : Ω)‖ < 1 → ‖π f‖ < 1) : IsAdmissiblePoint (normLtOneIdeal R) π :=
  ⟨h1, fun _ ha => norm_lt_one_of_mem_normLtOneIdeal π h1 h2 ha⟩

theorem mem_normLtOneIdeal_iff {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hR : ∀ f ∈ R, ‖f‖ ≤ 1) (a : R) :
    a ∈ normLtOneIdeal R ↔ ‖(a : Ω)‖ < 1 :=
  ⟨fun ha => norm_lt_one_of_mem_normLtOneIdeal (R.val : R →+* Ω) (fun f => hR _ f.2) (fun _ h => h) ha, mem_normLtOneIdeal⟩

theorem isAdmissiblePoint_val {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hR : ∀ f ∈ R, ‖f‖ ≤ 1) :
    IsAdmissiblePoint (normLtOneIdeal R) (R.val : R →+* Ω) :=
  isAdmissiblePoint_of_norm_le_one _ (fun f => hR _ f.2) (fun _ h => h)

theorem normLtOneIdeal_isPrime {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hR : ∀ f ∈ R, ‖f‖ ≤ 1) : (normLtOneIdeal R).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} hab => ?_⟩
  · have := (mem_normLtOneIdeal_iff hR 1).1 h
    simp at this
  · rw [mem_normLtOneIdeal_iff hR] at hab ⊢
    rw [mem_normLtOneIdeal_iff hR]
    by_contra hc
    push Not at hc
    have : (1 : ℝ) ≤ ‖((a * b : R) : Ω)‖ := by
      rw [Subalgebra.coe_mul, norm_mul]
      exact one_le_mul_of_one_le_of_one_le hc.1 hc.2
    exact absurd hab (not_lt.2 this)

theorem isAdmissiblePoint_comp_inclusion {R S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h : R ≤ S)
    (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsCentredPoint S ![] π) :
    IsAdmissiblePoint (normLtOneIdeal R) ((π.comp (Subalgebra.inclusion h) : R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : R →+* Ω) :=
  isAdmissiblePoint_of_norm_le_one _ (fun _ => (hπ.1 _).1) (fun _ hf => (hπ.1 _).2 hf)

section
variable {A B : Type*} [CommRing A] [CommRing B]

theorem eval₂_toMvPolynomial (π : A →+* B) (y : Unit → B) (P : A[X]) :
    MvPolynomial.eval₂ π y (P.toMvPolynomial ()) = P.eval₂ π (y ()) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, MvPolynomial.eval₂_add, hp, hq]
  | monomial n a => simp [Polynomial.toMvPolynomial, Polynomial.aeval_monomial]

theorem pderiv_toMvPolynomial (P : A[X]) :
    MvPolynomial.pderiv () (P.toMvPolynomial ()) = (derivative P).toMvPolynomial () := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.toMvPolynomial, Polynomial.aeval_monomial, Polynomial.derivative_monomial]
    ring

end

end LocalHenselianPoints
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
