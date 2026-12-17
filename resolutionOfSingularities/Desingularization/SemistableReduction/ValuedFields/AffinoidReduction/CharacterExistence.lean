import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ReducedForm
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReducedFormOverField
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {K' : Subfield P}
  {M : ℕ} {x : Fin M → P}
  {R : Type u} [NormedField R] [IsUltrametricDist R] [CompleteSpace R] {φ : K' →+* R} {z : Fin M → R}

lemma isRestricted_one : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (1 : MvPowerSeries (Fin M) K') := by
  rw [← MvPolynomial.coe_one]
  exact isRestricted_coe _

lemma eval_restriction_one {S : Type u} [NormedCommRing S] [IsUltrametricDist S] (ψ : K' →+* S) (w : Fin M → S) :
    evalRing ψ w (1 : MvPowerSeries (Fin M) K') = 1 := by
  rw [← MvPolynomial.coe_one, evalRestricted_coe, MvPolynomial.eval₂_one]

theorem exists_character (A : Subring P)
    (haff : ∀ y ∈ A, ∃ c : MvPowerSeries (Fin M) K', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧
      evalRing K'.subtype x c = y)
    (hkill : ∀ D : MvPowerSeries (Fin M) K', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted D → evalRing K'.subtype x D = 0 → evalRing φ z D = 0)
    (hx : ∀ a, ‖x a‖ ≤ 1) (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (hz : ∀ a, ‖z a‖ ≤ 1) :
    ∃ χ : A →+* R, (∀ y : A, ‖χ y‖ ≤ ‖(y : P)‖) ∧
      ∀ (y : A) (c : MvPowerSeries (Fin M) K'), Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c → evalRing K'.subtype x c = y → χ y = evalRing φ z c := by
  classical
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  have h1R : ‖(1 : R)‖ ≤ 1 := by rw [norm_one]
  choose cf hcR hcb hce using fun y : A => haff y y.2
  have spec : ∀ (y : A) c, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c → evalRing K'.subtype x c = y → evalRing φ z (cf y) = evalRing φ z c := by
    intro y c hc hcy
    have h0 : evalRing K'.subtype x (c - cf y) = 0 := by
      rw [evalRestricted_sub map_sub h1P hx hc (hcR y), hcy, hce y, sub_self]
    have := hkill _ (isRestricted_sub hc (hcR y)) h0
    rw [evalRestricted_sub hφ h1R hz hc (hcR y), sub_eq_zero] at this
    exact this.symm
  let χ : A →+* R :=
    { toFun := fun y => evalRing φ z (cf y)
      map_one' := by
        rw [spec 1 1 isRestricted_one (by rw [eval_restriction_one]; rfl), eval_restriction_one]
      map_mul' := fun a b => by
        rw [spec (a * b) (cf a * cf b) (isRestricted_mul (hcR a) (hcR b))
          (by rw [evalRestricted_mul map_sub h1P hx (hcR a) (hcR b), hce a, hce b]; rfl),
          evalRestricted_mul hφ h1R hz (hcR a) (hcR b)]
      map_zero' := by
        rw [spec 0 0 Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_zero (by rw [evalRestricted_zero]; rfl), evalRestricted_zero]
      map_add' := fun a b => by
        rw [spec (a + b) (cf a + cf b) (isRestricted_add (hcR a) (hcR b))
          (by rw [Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.eval_add map_sub h1P hx (hcR a) (hcR b), hce a, hce b]; rfl),
          Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.eval_add hφ h1R hz (hcR a) (hcR b)] }
  refine ⟨χ, fun y => ?_, fun y c hc hcy => spec y c hc hcy⟩
  exact norm_evalRestricted_le hφ h1R hz (norm_nonneg _) (hcb y)

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReducedFormOverField
