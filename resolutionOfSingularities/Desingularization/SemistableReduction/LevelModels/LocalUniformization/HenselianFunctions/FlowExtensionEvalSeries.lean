import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BoundaryProductRatioSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianMapEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldHenselization
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.RatioSeriesCoefficients Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartSubringScaling

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem flowLetterExtensionEvalSeries : FlowLetterExtensionEvalSeries k Ω := by
  intro _ _ _ hB L A z ℓ hser C₁ C₂ ν T hT hSg zν hzν hzν1 π₂ σ hadm b co hb hco
  classical
  have h12 : chartSubring C₁ ≤ chartSubring C₂ := chartSubring_mono hT.le.1.1
  have hS₂ : (A.Sg : Set Ω) ⊆ C₂.R := hSg.trans hT.le.1.1
  have hN : ChartRingsNormal k Ω (normValuation Ω) := GroundFields.chartRingsNormal (isGround_of_isLargeExtension hB)
  have hn2 := isIntegrallyClosed_chartSubring hN C₂
  set π := evalPoint π₂ (fun _ : Fin 1 => σ) with hπdef
  have hπC : ∀ x : chartSubring C₂, π (C x) = π₂ x := fun x => by simp [hπdef, evalPoint]
  have hπX : π (X 0) = σ := by simp [hπdef, evalPoint]
  have hπ1 : ∀ x : chartSubring C₂, ‖π₂ x‖ ≤ 1 := fun x => by rw [← hπC]; exact hadm.1 _
  have hσ : ‖σ‖ ≤ 1 := by rw [← hπX]; exact hadm.1 _
  have hzm : (C zν : MvPolynomial (Fin 1) (chartSubring C₂)) ∈ extendedMaximalIdeal (restrictValuation (normValuation Ω) L) (chartSubring C₂) 1 :=
    Ideal.subset_span ⟨zν, by
      show ‖((zν : L) : Ω)‖₊ < 1
      have : ((‖((zν : L) : Ω)‖₊ : ℝ≥0) : ℝ) < 1 := by simpa using hzν1
      exact_mod_cast this, rfl⟩
  have hζ : ‖π₂ zν * σ‖ < 1 := by
    rw [norm_mul]
    have := hadm.2 _ hzm
    rw [hπC] at this
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hσ) this
  have hS₁ : ∀ f : axisSubalgebra A, (f : L) ∈ chartSubring C₁ := fun f => hSg f.2
  let incl : axisSubalgebra A →+* chartSubring C₁ :=
    { toFun := fun f => ⟨(f : L), hS₁ f⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let ψ₁ : axisSubalgebra A →+* Ω := (T π).comp incl
  let ψ₂ : axisSubalgebra A →+* Ω := axisSeriesRingHom A C₂ hS₂ hπ1 hζ
  have hψ₁ : ∀ f : axisSubalgebra A, ψ₁ f = T π ⟨(f : L), hS₁ f⟩ := fun _ => rfl
  have hbd : ∀ x : chartSubring C₁, ‖T π x - π₂ (Subring.inclusion h12 x)‖ < 1 ∧ ‖T π x‖ ≤ 1 := fun x => by
    have := IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hT.hf x (Subring.inclusion h12 x) rfl) π hadm
    rwa [hπC] at this
  have hk : ∀ c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω), ψ₁ (algebraMap _ _ c) = ψ₂ (algebraMap _ _ c) := by
    intro c
    rw [hψ₁, hT.const π hadm (c : k) _ (Subring.inclusion h12 ⟨_, hS₁ (algebraMap _ _ c)⟩) rfl rfl, hπC]
    exact (axisSeriesRingHom_algebraMap A C₂ hS₂ hπ1 hζ c _ rfl).symm
  obtain ⟨⟨P, hP⟩, hG⟩ := ExistsGradedTrivialExtension.containsGaussPoints_of_isLargeExtension hB L C₁
  obtain ⟨s₀, hs₀⟩ := hG P hP 1
  have hOver : PreservesValuation (normValuation Ω) P := fun f => hP f
  let π₀ := evalPoint (restrictPoint P (chartSubring C₂)) fun l => P (ν : L) * s₀ l
  have hadm0 : IsAdmissiblePoint (extendedMaximalIdeal (restrictValuation (normValuation Ω) L) (chartSubring C₂) 1) π₀ := by
    refine ExtensionTransfer.isAdmissiblePoint_evalPoint_of_norm_le_one (chartSubring C₂) _ (fun r => ⟨?_, fun h => ?_⟩) _ (fun l => ?_)
    · have : ‖P (r : L)‖₊ ≤ 1 := (hP r).trans_le (chartSubring_le_integer C₂ r.2)
      exact_mod_cast this
    · have : ‖P (r : L)‖₊ < 1 := (hP r).trans_lt h
      exact_mod_cast this
    · rw [norm_mul]
      have : ‖P (ν : L)‖₊ ≤ 1 := (hP _).trans_le (chartSubring_le_integer C₂ ν.2)
      exact mul_le_one₀ (by exact_mod_cast this) (norm_nonneg _) (hs₀.1 l)
  have hν0 : (ν : L) ≠ 0 := fun h => hT.mono.ne_zero (by rw [h]; rfl)
  have hinj : Function.Injective π₀ := evalPoint_injective_of_isGaussPoint hs₀ (chartSubring C₂) (chartSubring_le_integer C₂) ν hν0
  let pp : (ℕ → chartSubring C₂) → ℕ → MvPolynomial (Fin 1) (chartSubring C₂) := fun c d =>
    ∑ e ∈ Finset.range (d + 1), C (c e) * (C zν * X 0) ^ e
  have hp : ∀ (c : ℕ → chartSubring C₂) (d : ℕ) (π' : MvPolynomial (Fin 1) (chartSubring C₂) →+* Ω),
      π' (pp c d) = ∑ e ∈ Finset.range (d + 1), π' (C (c e)) * (π' (C zν) * π' (X 0)) ^ e :=
    fun c d π' => by
      simp [pp, map_sum, map_mul, map_pow]
  have hpπ : ∀ (c : ℕ → chartSubring C₂) (d : ℕ), (∀ e, d < e → c e = 0) →
      π (pp c d) = ∑' e, π₂ (c e) * (π₂ zν * σ) ^ e := fun c d hz => by
    rw [hp, tsum_eq_sum (s := Finset.range (d + 1)) fun e he => by
      rw [Finset.mem_range, not_lt] at he
      rw [hz e (by omega), map_zero, zero_mul]]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hπC, hπC, hπX]
  have hpol : ∀ (f : axisSubalgebra A) (d : ℕ), (∀ e, d < e → axisCoeff A C₂ hS₂ f e = 0) →
      ∀ π', IsAdmissiblePoint (extendedMaximalIdeal (restrictValuation (normValuation Ω) L) (chartSubring C₂) 1) π' →
        T π' ⟨(f : L), hS₁ f⟩ = π' (pp (axisCoeff A C₂ hS₂ f) d) := by
    intro f d hz
    have hzL : ∀ e, d < e → PowerSeries.coeff e (A.τ (f : L)) = 0 := fun e he => by
      have := congrArg (fun x : chartSubring C₂ => (x : L)) (hz e he)
      simpa [coe_axisCoeff] using this
    let t1 : chartSubring C₁ := ⟨(f : L), hS₁ f⟩
    have h0 : T π₀ t1 = π₀ (pp (axisCoeff A C₂ hS₂ f) d) := by
      rw [hT.act P s₀ hP hs₀.1, hp]
      have hs := hser P s₀ hOver hs₀.1 (f : L) f.2
      have hs' : HasSum (fun e => P (PowerSeries.coeff e (A.τ (f : L))) * (P z * s₀ 0) ^ e)
          (∑ e ∈ Finset.range (d + 1), P (PowerSeries.coeff e (A.τ (f : L))) * (P z * s₀ 0) ^ e) :=
        hasSum_sum_of_ne_finset_zero fun e he => by
          rw [Finset.mem_range, not_lt] at he
          rw [hzL e (by omega), map_zero, zero_mul]
      have e1 := hs.unique hs'
      rw [show (restrictPoint (ℓ.act P s₀) (chartSubring C₁)) t1 = ℓ.act P s₀ (f : L) from rfl, e1]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [π₀, evalPoint, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', restrictPoint, RingHom.comp_apply,
        Subring.coe_subtype, RingHom.coe_coe]
      rw [← hzν, map_mul]
      rw [mul_assoc (P (zν : L))]
      rfl
    exact ExistsChartTowerWithCloseCommutators.isHenselianFunction_eq_of_eq_at_injective (restrictValuation (normValuation Ω) L) (chartSubring C₂) (chartSubring_le_integer C₂) hn2 (f := fun π' => T π' t1)
      (g := fun π' => π' (pp (axisCoeff A C₂ hS₂ f) d))
      ⟨_, hT.hf t1 (Subring.inclusion h12 t1) rfl⟩ ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩ π₀ hadm0 hinj h0
  have ht : ∀ i, ψ₁ (coordinate A i) = ψ₂ (coordinate A i) := by
    intro i
    obtain ⟨d, hd⟩ := A.poly i
    have hz : ∀ e, d < e → axisCoeff A C₂ hS₂ (coordinate A i) e = 0 := fun e he => by
      apply Subtype.ext
      rw [coe_axisCoeff, ZeroMemClass.coe_zero]
      have h := hd e he
      unfold seriesCoeff at h
      exact_mod_cast h
    rw [hψ₁, hpol (coordinate A i) d hz π hadm, hpπ _ d hz]
    rfl
  have hx : ψ₁ (xZero A) = ψ₂ (xZero A) := by
    obtain ⟨d, hd⟩ := exists_ratioCoeff_eq_zero_of_lt A C₂ hS₂
    have hdu : ∀ e, d < e → axisCoeff A C₂ hS₂ (boundaryProduct A) e = 0 := fun e he => by
      rw [axisCoeff_boundaryProduct, hd e he, mul_zero]
    obtain ⟨xR, hxR⟩ : ∃ x, x = axisCoeff A C₂ hS₂ (xZero A) 0 := ⟨_, rfl⟩
    obtain ⟨uR, huR⟩ : ∃ x, x = axisCoeff A C₂ hS₂ (boundaryProduct A) 0 := ⟨_, rfl⟩
    have hxL : (xR : L) = A.x0 := by rw [hxR, coe_axisCoeff_zero_eq_self]; rfl
    have huL : (uR : L) = (boundaryProduct A : L) := by rw [huR, coe_axisCoeff_zero_eq_self]
    let x1 : chartSubring C₁ := ⟨A.x0, hS₁ (xZero A)⟩
    let u1 : chartSubring C₁ := ⟨(boundaryProduct A : L), hS₁ (boundaryProduct A)⟩
    have hppu : pp (axisCoeff A C₂ hS₂ (boundaryProduct A)) d = C uR * pp (ratioCoeff A C₂ hS₂) d := by
      show ∑ e ∈ Finset.range (d + 1), _ = C uR * ∑ e ∈ Finset.range (d + 1), _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [axisCoeff_boundaryProduct, ← huR, C_mul, mul_assoc]
    have h0 : T π₀ x1 * π₀ (pp (ratioCoeff A C₂ hS₂) d) = π₀ (C xR) := by
      have hu0 : π₀ (C uR) ≠ 0 := fun h => by
        have h1 : (C uR : MvPolynomial (Fin 1) (chartSubring C₂)) = 0 := hinj (by rw [h, map_zero])
        have h2 : uR = 0 := MvPolynomial.C_eq_zero.1 h1
        rw [h2] at huL
        exact coe_boundaryProduct_ne_zero huL.symm
      apply mul_right_cancel₀ hu0
      have e1 : T π₀ x1 * T π₀ u1 = π₀ (C (xR * uR)) := by
        rw [← map_mul]
        exact hT.const π₀ hadm0 A.ϖ _ _ complementCoord_mul_boundaryProduct (by
          show A.x0 * (boundaryProduct A : L) = (xR : L) * (uR : L)
          rw [hxL, huL])
      have e2 : T π₀ u1 = π₀ (C uR) * π₀ (pp (ratioCoeff A C₂ hS₂) d) := by
        rw [← map_mul, ← hppu]; exact hpol (boundaryProduct A) d hdu π₀ hadm0
      calc T π₀ x1 * π₀ (pp (ratioCoeff A C₂ hS₂) d) * π₀ (C uR) = T π₀ x1 * T π₀ u1 := by
            rw [e2]; ring
        _ = π₀ (C xR) * π₀ (C uR) := by rw [e1, C_mul, map_mul]
    have key := ExistsChartTowerWithCloseCommutators.isHenselianFunction_eq_of_eq_at_injective (restrictValuation (normValuation Ω) L) (chartSubring C₂) (chartSubring_le_integer C₂) hn2
      (f := fun π' => T π' x1 * π' (pp (ratioCoeff A C₂ hS₂) d)) (g := fun π' => π' (C xR))
      ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_mul (hT.hf x1 (Subring.inclusion h12 x1) rfl) (IsHenselianFunction.isHenselianFunctionWithResidue_apply _)⟩ ⟨_, IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩
      π₀ hadm0 hinj h0 π hadm
    have key' : ψ₁ (xZero A) * ∑' e, π₂ (ratioCoeff A C₂ hS₂ e) * (π₂ zν * σ) ^ e = π₂ xR := by
      rw [← hpπ _ d hd, ← hπC]; exact key
    refine mul_right_cancel₀ (tsum_ratioCoeff_mul_pow_ne_zero A C₂ hS₂ hπ1 hζ) (key'.trans ?_)
    rw [hxR]; exact (axisSeriesRingHom_xZero_mul_tsum_ratioCoeff A C₂ hS₂ hπ1 hζ).symm
  have hθ : ψ₁ (theta A) = ψ₂ (theta A) := by
    refine ringHom_theta_eq_of_norm_sub_lt_one ψ₁ ψ₂ hk hx ht (fun f => (hbd _).2) (norm_axisSeriesRingHom_le_one A C₂ hS₂ hπ1 hζ _) ?_
    let x : chartSubring C₂ := ⟨A.θ, hS₂ (etaleGenerator_mem_axisSubalgebra A)⟩
    have h1 : ‖ψ₂ (theta A) - π₂ x‖ < 1 := norm_axisSeriesRingHom_sub_lt_one A C₂ hS₂ hπ1 hζ (theta A) x rfl
    have h2 : ‖ψ₁ (theta A) - π₂ x‖ < 1 := (hbd ⟨A.θ, hS₁ (theta A)⟩).1
    have e : ψ₂ (theta A) - ψ₁ (theta A) = (ψ₂ (theta A) - π₂ x) + -(ψ₁ (theta A) - π₂ x) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 ?_)
    rw [norm_neg]; exact h2
  have hall := ringHom_eq_of_eq_on_generators ψ₁ ψ₂ hk hx ht hθ
  let b' : axisSubalgebra A := ⟨(b : L), hb⟩
  have hcoe : ∀ e, co e = axisCoeff A C₂ hS₂ b' e := fun e => Subtype.ext (Subtype.ext (hco e))
  have hsum := (summable_mul_pow (a := fun e => π₂ (co e)) (fun e => hπ1 _) hζ).hasSum
  have e1 : T π b = ∑' e, π₂ (axisCoeff A C₂ hS₂ b' e) * (π₂ zν * σ) ^ e := hall b'
  rw [e1]
  convert hsum using 1
  exact tsum_congr fun e => by rw [hcoe]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
