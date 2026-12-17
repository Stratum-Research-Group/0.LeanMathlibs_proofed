import Desingularization.LogResolution.OrthonormalFrames.SmallValueReduction
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.SmallValueReduction
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {K' : Subfield P}
  {M : ℕ} {x : Fin M → P}
  {R : Type u} [NormedField R] [IsUltrametricDist R] [CompleteSpace R] {φ : K' →+* R} {z : Fin M → R}

lemma isRestricted_one : Desingularization.NonarchimedeanAnalysis.IsRestricted (1 : MvPowerSeries (Fin M) K') := by
  rw [← MvPolynomial.coe_one]
  exact isRestricted_coe _

lemma evalSeriesVia_one {S : Type u} [NormedCommRing S] [IsUltrametricDist S] (ψ : K' →+* S) (w : Fin M → S) :
    evalSeriesVia ψ w (1 : MvPowerSeries (Fin M) K') = 1 := by
  rw [← MvPolynomial.coe_one, evalSeriesVia_coe, MvPolynomial.eval₂_one]

theorem exists_ringHom_norm_le_evalSeriesVia (A : Subring P)
    (haff : ∀ y ∈ A, ∃ c : MvPowerSeries (Fin M) K', Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧
      evalSeriesVia K'.subtype x c = y)
    (hkill : ∀ D : MvPowerSeries (Fin M) K', Desingularization.NonarchimedeanAnalysis.IsRestricted D → evalSeriesVia K'.subtype x D = 0 → evalSeriesVia φ z D = 0)
    (hx : ∀ a, ‖x a‖ ≤ 1) (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (hz : ∀ a, ‖z a‖ ≤ 1) :
    ∃ χ : A →+* R, (∀ y : A, ‖χ y‖ ≤ ‖(y : P)‖) ∧
      ∀ (y : A) (c : MvPowerSeries (Fin M) K'), Desingularization.NonarchimedeanAnalysis.IsRestricted c → evalSeriesVia K'.subtype x c = y → χ y = evalSeriesVia φ z c := by
  classical
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  have h1R : ‖(1 : R)‖ ≤ 1 := by rw [norm_one]
  choose cf hcR hcb hce using fun y : A => haff y y.2
  have spec : ∀ (y : A) c, Desingularization.NonarchimedeanAnalysis.IsRestricted c → evalSeriesVia K'.subtype x c = y → evalSeriesVia φ z (cf y) = evalSeriesVia φ z c := by
    intro y c hc hcy
    have h0 : evalSeriesVia K'.subtype x (c - cf y) = 0 := by
      rw [evalSeriesVia_sub norm_subtype_le h1P hx hc (hcR y), hcy, hce y, sub_self]
    have key := hkill _ (isRestricted_sub hc (hcR y)) h0
    rw [evalSeriesVia_sub hφ h1R hz hc (hcR y), sub_eq_zero] at key
    exact key.symm
  let χ : A →+* R :=
    { toFun := fun y => evalSeriesVia φ z (cf y)
      map_one' := by
        rw [spec 1 1 isRestricted_one (by rw [evalSeriesVia_one]; rfl), evalSeriesVia_one]
      map_mul' := fun a b => by
        rw [spec (a * b) (cf a * cf b) (isRestricted_mul (hcR a) (hcR b))
          (by rw [evalSeriesVia_mul norm_subtype_le h1P hx (hcR a) (hcR b), hce a, hce b]; rfl),
          evalSeriesVia_mul hφ h1R hz (hcR a) (hcR b)]
      map_zero' := by
        rw [spec 0 0 Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero (by rw [evalSeriesVia_zero]; rfl), evalSeriesVia_zero]
      map_add' := fun a b => by
        rw [spec (a + b) (cf a + cf b) (isRestricted_add (hcR a) (hcR b))
          (by rw [evalSeriesVia_add norm_subtype_le h1P hx (hcR a) (hcR b), hce a, hce b]; rfl),
          evalSeriesVia_add hφ h1R hz (hcR a) (hcR b)] }
  refine ⟨χ, fun y => ?_, fun y c hc hcy => spec y c hc hcy⟩
  exact norm_evalSeriesVia_le hφ h1R hz (norm_nonneg _) (hcb y)

end
end Desingularization.LogResolution.DeckTransformations.SmallValueReduction
