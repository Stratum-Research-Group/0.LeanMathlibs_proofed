import Desingularization.SemistableReduction.StableCharts.CoordinateLinePrimitiveElement
import Desingularization.SemistableReduction.StableCharts.HenselianMapExamples
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseHenselization
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.FormalFlows.CoefficientChartSeries Desingularization.SemistableReduction.FormalFlows.TowerExtensions.ChartSubring

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem hasSumCoordinateSeriesLetterExtension : HasSumCoordinateSeriesLetterExtension k Ω := by
  intro _ _ _ hB L A z ℓ hser C₁ C₂ ν T hT hSg zν hzν hzν1 π₂ σ hadm b co hb hco
  classical
  have h12 : chartSubring C₁ ≤ chartSubring C₂ := chartSubring_mono hT.le.1.1
  have hS₂ : (A.Sg : Set Ω) ⊆ C₂.R := hSg.trans hT.le.1.1
  have hN : ChartsIntegrallyClosed k Ω (normValuation Ω) := TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase (normValuation_algebraMap_eq_one hB)
  have hn2 := isIntegrallyClosed_chartSubring hN C₂
  set π := Desingularization.HenselianFunctions.evalPoint π₂ (fun _ : Fin 1 => σ) with hπdef
  have hπC : ∀ x : chartSubring C₂, π (C x) = π₂ x := fun x => by simp [hπdef, Desingularization.HenselianFunctions.evalPoint]
  have hπX : π (X 0) = σ := by simp [hπdef, Desingularization.HenselianFunctions.evalPoint]
  have hπ1 : ∀ x : chartSubring C₂, ‖π₂ x‖ ≤ 1 := fun x => by rw [← hπC]; exact hadm.1 _
  have hσ : ‖σ‖ ≤ 1 := by rw [← hπX]; exact hadm.1 _
  have hzm : (C zν : MvPolynomial (Fin 1) (chartSubring C₂)) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (chartSubring C₂) 1 := Ideal.subset_span ⟨zν, by
      show ‖((zν : L) : Ω)‖₊ < 1
      have : ((‖((zν : L) : Ω)‖₊ : ℝ≥0) : ℝ) < 1 := by simpa using hzν1
      exact_mod_cast this, rfl⟩
  have hζ : ‖π₂ zν * σ‖ < 1 := by
    rw [norm_mul]
    have := hadm.2 _ hzm
    rw [hπC] at this
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hσ) this
  have hS₁ : ∀ f : axisRing A, (f : L) ∈ chartSubring C₁ := fun f => hSg f.2
  let incl : axisRing A →+* chartSubring C₁ :=
    { toFun := fun f => ⟨(f : L), hS₁ f⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let ψ₁ : axisRing A →+* Ω := (T π).comp incl
  let ψ₂ : axisRing A →+* Ω := axisSeriesRingHom A C₂ hS₂ hπ1 hζ
  have hψ₁ : ∀ f : axisRing A, ψ₁ f = T π ⟨(f : L), hS₁ f⟩ := fun _ => rfl
  have hbd : ∀ x : chartSubring C₁, ‖T π x - π₂ (Subring.inclusion h12 x)‖ < 1 ∧ ‖T π x‖ ≤ 1 := fun x => by
    have := Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (hT.hf x (Subring.inclusion h12 x) rfl) π hadm
    rwa [hπC] at this
  have hk : ∀ c : k, ψ₁ (algebraMap k _ c) = ψ₂ (algebraMap k _ c) := by
    intro c
    have hc : ((algebraMap k L c : L) : Ω) ∈ C₂.R := hS₂ (A.Sg.algebraMap_mem c)
    rw [hψ₁, hT.const π hadm c _ (Subring.inclusion h12 ⟨_, hS₁ (algebraMap k _ c)⟩) rfl rfl, hπC]
    exact (axisSeriesRingHom_algebraMap A C₂ hS₂ hπ1 hζ c _ rfl).symm
  obtain ⟨⟨P, hP⟩, hG⟩ := ExistsLetterExtension.hasGaussPointsOverValuation_of_largeField hB L C₁
  obtain ⟨s₀, hs₀⟩ := hG P hP 1
  have hOver : IsOverValuation (normValuation Ω) P := fun f => hP f
  let π₀ := Desingularization.HenselianFunctions.evalPoint (restrictPoint P (chartSubring C₂)) fun l => P (ν : L) * s₀ l
  have hadm0 : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (chartSubring C₂) 1) π₀ := by
    refine HenselianExtensionMap.isAdmissible_evalPoint_of_norm_le_one (chartSubring C₂) _ (fun r => ⟨?_, fun h => ?_⟩) _ (fun l => ?_)
    · have : ‖P (r : L)‖₊ ≤ 1 := (hP r).trans_le (chartSubring_le_integer C₂ r.2)
      exact_mod_cast this
    · have : ‖P (r : L)‖₊ < 1 := (hP r).trans_lt h
      exact_mod_cast this
    · rw [norm_mul]
      have : ‖P (ν : L)‖₊ ≤ 1 := (hP _).trans_le (chartSubring_le_integer C₂ ν.2)
      exact mul_le_one₀ (by exact_mod_cast this) (norm_nonneg _) (hs₀.1 l)
  have hν0 : (ν : L) ≠ 0 := fun h => hT.mono.ne_zero (by rw [h]; rfl)
  have hinj : Function.Injective π₀ := evalPoint_injective hs₀ (chartSubring C₂) (chartSubring_le_integer C₂) ν hν0
  have ht : ∀ i, ψ₁ (axisCoordinate A i) = ψ₂ (axisCoordinate A i) := by
    intro i
    obtain ⟨d, hd⟩ := A.poly i
    have hz : ∀ e, d < e → axisCoeffChart A C₂ hS₂ (axisCoordinate A i) e = 0 := fun e he => by
      apply Subtype.ext
      rw [coe_axisCoeffChart, ZeroMemClass.coe_zero]
      have h := hd e he
      unfold powerSeriesCoeff at h
      exact_mod_cast h
    have hzL : ∀ e, d < e → PowerSeries.coeff e (A.τ (A.tt i)) = 0 := fun e he => by
      have := congrArg (fun x : chartSubring C₂ => (x : L)) (hz e he)
      simpa [coe_axisCoeffChart, axisCoordinate] using this
    set c := axisCoeffChart A C₂ hS₂ (axisCoordinate A i) with hcdef
    let p : MvPolynomial (Fin 1) (chartSubring C₂) := ∑ e ∈ Finset.range (d + 1), C (c e) * (C zν * X 0) ^ e
    have hp : ∀ π' : MvPolynomial (Fin 1) (chartSubring C₂) →+* Ω,
        π' p = ∑ e ∈ Finset.range (d + 1), π' (C (c e)) * (π' (C zν) * π' (X 0)) ^ e := fun π' => by
      simp [p, map_sum, map_mul, map_pow]
    let t1 : chartSubring C₁ := ⟨A.tt i, hS₁ (axisCoordinate A i)⟩
    have h0 : T π₀ t1 = π₀ p := by
      rw [hT.act P s₀ hP hs₀.1, hp]
      have hs := hser P s₀ hOver hs₀.1 (A.tt i) (A.tt_mem i)
      have hs' : HasSum (fun e => P (PowerSeries.coeff e (A.τ (A.tt i))) * (P z * s₀ 0) ^ e)
          (∑ e ∈ Finset.range (d + 1), P (PowerSeries.coeff e (A.τ (A.tt i))) * (P z * s₀ 0) ^ e) :=
        hasSum_sum_of_ne_finset_zero fun e he => by
          rw [Finset.mem_range, not_lt] at he
          rw [hzL e (by omega), map_zero, zero_mul]
      have e1 := hs.unique hs'
      rw [show (restrictPoint (ℓ.act P s₀) (chartSubring C₁)) t1 = ℓ.act P s₀ (A.tt i) from rfl, e1]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [π₀, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', restrictPoint, RingHom.comp_apply,
        Subring.coe_subtype, RingHom.coe_coe]
      rw [← hzν, map_mul]
      rw [mul_assoc (P (zν : L))]
      rfl
    have key := ExistsChartTowerInvertingActions.isHenselianFunction_eq_of_eq_at_injective (Desingularization.restrict (normValuation Ω) L) (chartSubring C₂) (chartSubring_le_integer C₂) hn2 (f := fun π' => T π' t1) (g := fun π' => π' p)
      ⟨_, hT.hf t1 (Subring.inclusion h12 t1) rfl⟩ ⟨p, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply p⟩ π₀ hadm0 hinj h0 π hadm
    rw [hψ₁]
    refine key.trans ?_
    rw [hp, axisSeriesRingHom_apply, tsum_eq_sum (s := Finset.range (d + 1)) fun e he => by
      rw [Finset.mem_range, not_lt] at he
      rw [show axisCoeffChart A C₂ hS₂ (axisCoordinate A i) e = 0 from hz e (by omega), map_zero, zero_mul]]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hπC, hπC, hπX]
  have hθ : ψ₁ (axisPrimitiveElement A) = ψ₂ (axisPrimitiveElement A) := by
    refine ringHom_axisPrimitiveElement_eq_of_norm_sub_lt_one ψ₁ ψ₂ hk ht (fun f => (hbd _).2) (norm_axisSeriesRingHom_le_one A C₂ hS₂ hπ1 hζ _) ?_
    let x : chartSubring C₂ := ⟨A.θ, hS₂ (etaleGen_mem_axisRing A)⟩
    have h1 : ‖ψ₂ (axisPrimitiveElement A) - π₂ x‖ < 1 := norm_axisSeriesRingHom_sub_lt_one A C₂ hS₂ hπ1 hζ (axisPrimitiveElement A) x rfl
    have h2 : ‖ψ₁ (axisPrimitiveElement A) - π₂ x‖ < 1 := (hbd ⟨A.θ, hS₁ (axisPrimitiveElement A)⟩).1
    have e : ψ₂ (axisPrimitiveElement A) - ψ₁ (axisPrimitiveElement A) = (ψ₂ (axisPrimitiveElement A) - π₂ x) + -(ψ₁ (axisPrimitiveElement A) - π₂ x) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 ?_)
    rw [norm_neg]; exact h2
  have hall := axisRing_ringHom_ext ψ₁ ψ₂ hk ht hθ
  let b' : axisRing A := ⟨(b : L), hb⟩
  have hcoe : ∀ e, co e = axisCoeffChart A C₂ hS₂ b' e := fun e => Subtype.ext (Subtype.ext (hco e))
  have hsum := (summable_mul_pow (a := fun e => π₂ (co e)) (fun e => hπ1 _) hζ).hasSum
  have e1 : T π b = ∑' e, π₂ (axisCoeffChart A C₂ hS₂ b' e) * (π₂ zν * σ) ^ e := hall b'
  rw [e1]
  convert hsum using 1
  exact tsum_congr fun e => by rw [hcoe]

end Desingularization.SemistableReduction.FormalFlows
