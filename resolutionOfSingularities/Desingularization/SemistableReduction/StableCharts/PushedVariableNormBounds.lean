import Desingularization.SemistableReduction.StableCharts.ShiftPreservation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem norm_pushVariables (Y : PushedValuation X) (i : Fin X.e) : ‖Y.s' i‖ = 1 := by
  have h := Y.gauss.1 (Fin.natAdd 1 (Fin.castAdd X.e i))
  rw [normValuation_apply, Fin.append_right, Fin.append_left, Fin.append_right] at h
  simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) h

theorem norm_parameter (Y : PushedValuation X) : ‖Y.u‖ = Y.ru := by
  rw [← coe_nnnorm, nnnorm_parameter]

theorem nnnorm_pushVariables_div_parameter_le_radius (Y : PushedValuation X) (i : Fin X.e) : ‖Y.s' i / Y.u‖₊ ≤ X.ρ := by
  have h : ‖Y.s' i / Y.u‖ ≤ X.ρ := by
    rw [norm_div, norm_pushVariables, norm_parameter]
    have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
    have h2 : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
    rw [div_le_iff₀ hr]
    linarith
  exact_mod_cast h

theorem norm_secondNormalizer_mul_pushVariables_div_le_one (Y : PushedValuation X) (i : Fin X.e) : ‖((X.ν₂ : K) : Ω) * (Y.s' i / Y.u)‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : (X.ρ : ℝ) * ‖((X.ν₂ : K) : Ω)‖ ≤ 1 := by exact_mod_cast X.ν_le.1
  have h2 : ‖Y.s' i / Y.u‖ ≤ X.ρ := by exact_mod_cast nnnorm_pushVariables_div_parameter_le_radius Y i
  nlinarith [norm_nonneg ((X.ν₂ : K) : Ω), norm_nonneg (Y.s' i / Y.u)]

theorem isAdmissible_evalPoint_restrictPoint (C : MonomialChart (normValuation Ω) K) {e : ℕ} (t : Fin e → Ω) (ht : ∀ i, ‖t i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring C) e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring C)) t) := by
  refine HenselianExtensionMap.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (chartSubring C) _ (fun r => ⟨?_, fun hr => ?_⟩) t ht
  · have := MonomialElements.nnnorm_le_one_of_mem_localRing C r.2
    exact_mod_cast this
  · have : normValuation Ω ((r : K) : Ω) < 1 := hr
    rw [normValuation_apply] at this
    exact_mod_cast this

theorem isAdmissible_span_restrictPoint (C : MonomialChart (normValuation Ω) K) :
    Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : chartSubring C | ‖((f : K) : Ω)‖ < 1}) (restrictPoint K.val (chartSubring C)) := by
  refine ⟨fun r => by have := MonomialElements.nnnorm_le_one_of_mem_localRing C r.2; exact_mod_cast this, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hy hz)
  | smul r y _ hy =>
    rw [smul_eq_mul, map_mul, norm_mul]
    have h1 : ‖restrictPoint K.val (chartSubring C) r‖ ≤ 1 := by
      have := MonomialElements.nnnorm_le_one_of_mem_localRing C r.2
      exact_mod_cast this
    calc _ ≤ 1 * ‖restrictPoint K.val (chartSubring C) y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy
