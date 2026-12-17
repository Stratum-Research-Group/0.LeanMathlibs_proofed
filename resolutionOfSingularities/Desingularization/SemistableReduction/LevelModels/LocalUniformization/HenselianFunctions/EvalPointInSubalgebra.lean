import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionComposition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartCompatibleSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
namespace BallPointExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1}

def chartRingToSubalgebra (X : ChartTower p K a FF ℓA) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hC2S : X.C₂.R ≤ S) : chartSubring X.C₂ →+* S :=
  { toFun := fun b => ⟨((b : K) : Ω), hC2S b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
    map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem coe_chartRingToSubalgebra (X : ChartTower p K a FF ℓA) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hC2S : X.C₂.R ≤ S) (b : chartSubring X.C₂) :
    ((chartRingToSubalgebra X S hC2S b : S) : Ω) = ((b : K) : Ω) := rfl

noncomputable def evalPointInSubalgebra (X : ChartTower p K a FF ℓA) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S) :
    MvPolynomial (Fin X.e) (chartSubring X.C₂) →+* S :=
  eval₂Hom (chartRingToSubalgebra X S hC2S) t

theorem norm_chartSubring_le_one (X : ChartTower p K a FF ℓA) (b : chartSubring X.C₂) : ‖((b : K) : Ω)‖ ≤ 1 := by
  have h := MonomialElements.nnnorm_le_one_of_mem_chart_ring X.C₂ b.2
  rw [← coe_nnnorm]
  exact_mod_cast h

theorem coe_evalPointInSubalgebra_apply (X : ChartTower p K a FF ℓA) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S)
    (q : MvPolynomial (Fin X.e) (chartSubring X.C₂)) :
    ((evalPointInSubalgebra X S hC2S t q : S) : Ω) = eval₂ ((S.val : S →+* Ω).comp (chartRingToSubalgebra X S hC2S)) (fun i => (t i : Ω)) q :=
  MvPolynomial.eval₂_comp_left (S.val : S →+* Ω) (chartRingToSubalgebra X S hC2S) t q

theorem isAdmissiblePoint_evalPointInSubalgebra (X : ChartTower p K a FF ℓA) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S)
    (ht : ∀ i, ‖(t i : Ω)‖ < 1) :
    IsAdmissiblePoint (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₂) X.e) ((S.val : S →+* Ω).comp (evalPointInSubalgebra X S hC2S t)) := by
  have hle : ∀ q, ‖(S.val : S →+* Ω) (evalPointInSubalgebra X S hC2S t q)‖ ≤ 1 := by
    intro q
    show ‖((evalPointInSubalgebra X S hC2S t q : S) : Ω)‖ ≤ 1
    rw [coe_evalPointInSubalgebra_apply, MvPolynomial.eval₂_eq']
    refine norm_sum_le_one _ _ fun d _ => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_one₀ (norm_chartSubring_le_one X _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ht i).le
  refine ⟨hle, fun q hq => ?_⟩
  refine Submodule.span_induction (p := fun q _ => ‖((S.val : S →+* Ω).comp (evalPointInSubalgebra X S hC2S t)) q‖ < 1)
    ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨r, hr, rfl⟩
    show ‖((evalPointInSubalgebra X S hC2S t (MvPolynomial.C r) : S) : Ω)‖ < 1
    rw [coe_evalPointInSubalgebra_apply, eval₂_C]
    show ‖(((chartRingToSubalgebra X S hC2S) r : S) : Ω)‖ < 1
    rw [coe_chartRingToSubalgebra]
    have h1 : ‖(((r : chartSubring X.C₂) : K) : Ω)‖₊ < 1 := hr
    have h2 := NNReal.coe_lt_coe.mpr h1
    simpa using h2
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  · intro x y _ hy
    rw [smul_eq_mul, map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hle x)).trans_lt hy

theorem val_comp_evalPointInSubalgebra (X : ChartTower p K a FF ℓA) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S) :
    (S.val : S →+* Ω).comp (evalPointInSubalgebra X S hC2S t) =
      evalPoint ((S.val : S →+* Ω).comp (chartRingToSubalgebra X S hC2S)) (fun i => (t i : Ω)) := by
  ext q
  · simp [evalPointInSubalgebra, evalPoint, chartRingToSubalgebra]
  · simp [evalPointInSubalgebra, evalPoint]

theorem algHom_comp_evalPointInSubalgebra (X : ChartTower p K a FF ℓA) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S)
    (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (π₂ : chartSubring X.C₂ →+* Ω) (h1 : ∀ b, π₂ b = π (chartRingToSubalgebra X S hC2S b)) (v : Fin X.e → Ω)
    (hv : ∀ i, π (t i) = v i) : (π : S →+* Ω).comp (evalPointInSubalgebra X S hC2S t) = evalPoint π₂ v := by
  ext q
  · simp [evalPointInSubalgebra, evalPoint, h1]
  · simp [evalPointInSubalgebra, evalPoint, hv]

end BallPointExtension
end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
