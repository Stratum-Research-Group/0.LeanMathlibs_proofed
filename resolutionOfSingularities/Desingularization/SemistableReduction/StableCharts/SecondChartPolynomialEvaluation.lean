import Desingularization.SemistableReduction.StableCharts.HenselianFunctionWithResidueComposition
import Desingularization.SemistableReduction.StableCharts.SpecializationRespectsChart
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
namespace BallPointLevels
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1}

def secondChartToSubalgebra (X : ChartTowerData p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) : chartSubring X.C₂ →+* S :=
  { toFun := fun b => ⟨((b : K) : Ω), hC2S b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
    map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem coe_secondChartToSubalgebra (X : ChartTowerData p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (b : chartSubring X.C₂) :
    ((secondChartToSubalgebra X S hC2S b : S) : Ω) = ((b : K) : Ω) := rfl

noncomputable def secondChartPolyEval (X : ChartTowerData p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S) :
    MvPolynomial (Fin X.e) (chartSubring X.C₂) →+* S :=
  eval₂Hom (secondChartToSubalgebra X S hC2S) t

theorem norm_chartSubring_le_one (X : ChartTowerData p K a FF ℓA) (b : chartSubring X.C₂) : ‖((b : K) : Ω)‖ ≤ 1 := by
  have h := MonomialElements.nnnorm_le_one_of_mem_localRing X.C₂ b.2
  rw [← coe_nnnorm]
  exact_mod_cast h

theorem coe_secondChartPolyEval_apply (X : ChartTowerData p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S)
    (q : MvPolynomial (Fin X.e) (chartSubring X.C₂)) :
    ((secondChartPolyEval X S hC2S t q : S) : Ω) = eval₂ ((S.val : S →+* Ω).comp (secondChartToSubalgebra X S hC2S)) (fun i => (t i : Ω)) q :=
  MvPolynomial.eval₂_comp_left (S.val : S →+* Ω) (secondChartToSubalgebra X S hC2S) t q

theorem isAdmissible_secondChartPolyEval (X : ChartTowerData p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S)
    (ht : ∀ i, ‖(t i : Ω)‖ < 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₂) X.e) ((S.val : S →+* Ω).comp (secondChartPolyEval X S hC2S t)) := by
  have hle : ∀ q, ‖(S.val : S →+* Ω) (secondChartPolyEval X S hC2S t q)‖ ≤ 1 := by
    intro q
    show ‖((secondChartPolyEval X S hC2S t q : S) : Ω)‖ ≤ 1
    rw [coe_secondChartPolyEval_apply, MvPolynomial.eval₂_eq']
    refine norm_sum_le_one _ _ fun d _ => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_one₀ (norm_chartSubring_le_one X _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ht i).le
  refine ⟨hle, fun q hq => ?_⟩
  refine Submodule.span_induction (p := fun q _ => ‖((S.val : S →+* Ω).comp (secondChartPolyEval X S hC2S t)) q‖ < 1)
    ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨r, hr, rfl⟩
    show ‖((secondChartPolyEval X S hC2S t (MvPolynomial.C r) : S) : Ω)‖ < 1
    rw [coe_secondChartPolyEval_apply, eval₂_C]
    show ‖(((secondChartToSubalgebra X S hC2S) r : S) : Ω)‖ < 1
    rw [coe_secondChartToSubalgebra]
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

theorem val_comp_secondChartPolyEval (X : ChartTowerData p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S) :
    (S.val : S →+* Ω).comp (secondChartPolyEval X S hC2S t) =
      Desingularization.HenselianFunctions.evalPoint ((S.val : S →+* Ω).comp (secondChartToSubalgebra X S hC2S)) (fun i => (t i : Ω)) := by
  ext q
  · simp [secondChartPolyEval, Desingularization.HenselianFunctions.evalPoint, secondChartToSubalgebra]
  · simp [secondChartPolyEval, Desingularization.HenselianFunctions.evalPoint]

theorem algHom_comp_secondChartPolyEval (X : ChartTowerData p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S)
    (π : S →ₐ[k] Ω) (π₂ : chartSubring X.C₂ →+* Ω) (h1 : ∀ b, π₂ b = π (secondChartToSubalgebra X S hC2S b)) (v : Fin X.e → Ω)
    (hv : ∀ i, π (t i) = v i) : (π : S →+* Ω).comp (secondChartPolyEval X S hC2S t) = Desingularization.HenselianFunctions.evalPoint π₂ v := by
  ext q
  · simp [secondChartPolyEval, Desingularization.HenselianFunctions.evalPoint, h1]
  · simp [secondChartPolyEval, Desingularization.HenselianFunctions.evalPoint, hv]

end BallPointLevels
end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
