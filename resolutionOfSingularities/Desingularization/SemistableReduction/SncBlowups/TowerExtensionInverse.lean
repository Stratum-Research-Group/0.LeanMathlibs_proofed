import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ChartSubring
import Desingularization.SemistableReduction.SncBlowups.GaussTupleInverse
import Desingularization.SemistableReduction.StableCharts.CenteredPoints
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
open IntermediateField MvPolynomial
open scoped NNReal
universe u


namespace Desingularization.SemistableReduction.FormalFlows.TowerExtensions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.FormalFlows.TowerExtensions.ChartSubring Desingularization.SemistableReduction.SingularLocusIdeals.InverseLaw

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem thirdExtensionMap_evalPoint_eq_of_inverseLaw (hInv : Desingularization.SemistableReduction.SingularLocusIdeals.InverseLaw.InverseLaw X) (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k]
    (π : chartSubring X.C₄ →+* Ω) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : chartSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) π)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖π X.ν₄ * s i‖ ≤ 1) (b : chartSubring X.C₂) (b' : chartSubring X.C₄) (hbb : (b : K) = b') :
    X.T₃ false (Desingularization.HenselianFunctions.evalPoint (X.T₄ (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₄ * s i)) fun i => X.T₄ (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₄ * s i) X.ν₃ * s i) b =
      π b' := by
  have hN : ChartsIntegrallyClosed k Ω (normValuation Ω) := TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase (normValuation_algebraMap_eq_one hB)
  have hn4 := isIntegrallyClosed_chartSubring hN X.C₄
  have h23 : chartSubring X.C₂ ≤ chartSubring X.C₃ := chartSubring_mono (X.h₃ false).le.1.1
  have h34 : chartSubring X.C₃ ≤ chartSubring X.C₄ := chartSubring_mono X.h₄.le.1.1
  have hν4 : ((X.ν₄ : K) : Ω) ≠ 0 := X.h₄.mono.ne_zero
  have hν4K : (X.ν₄ : K) ≠ 0 := fun h => hν4 (by rw [h]; rfl)
  set v := Desingularization.restrict (normValuation Ω) K with hv
  let r : chartSubring X.C₄ := ⟨(X.ν₃ : K) / (X.ν₄ : K), by
    show (((X.ν₃ : K) / (X.ν₄ : K) : K) : Ω) ∈ X.C₄.R
    rw [IntermediateField.coe_div]; exact X.ratio.2⟩
  have hrν : r * X.ν₄ = Subring.inclusion h34 X.ν₃ := by
    apply Subtype.ext
    show (X.ν₃ : K) / (X.ν₄ : K) * (X.ν₄ : K) = (X.ν₃ : K)
    field_simp
  obtain ⟨y, hy, hyT⟩ := X.h₄.unit X.ν₃ (Subring.inclusion h34 X.ν₃) rfl (X.h₃ false).mono
  let I : Ideal (MvPolynomial (Fin X.e) (chartSubring X.C₄)) := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (chartSubring X.C₄) X.e
  let z : (MvPolynomial (Fin X.e) (chartSubring X.C₄) →+* Ω) → Fin X.e → Ω :=
    fun π' i => π' (C r) * y π' * π' (MvPolynomial.X i)
  let Tm : (MvPolynomial (Fin X.e) (chartSubring X.C₄) →+* Ω) → (MvPolynomial (Fin X.e) (chartSubring X.C₃) →+* Ω) :=
    fun π' => Desingularization.HenselianFunctions.evalPoint (X.T₄ π') (z π')
  let τ₀ : chartSubring X.C₃ →+* MvPolynomial (Fin X.e) (chartSubring X.C₄) ⧸ I :=
    (Ideal.Quotient.mk I).comp ((C : chartSubring X.C₄ →+* MvPolynomial (Fin X.e) (chartSubring X.C₄)).comp (Subring.inclusion h34))
  let τ : MvPolynomial (Fin X.e) (chartSubring X.C₃) →+* MvPolynomial (Fin X.e) (chartSubring X.C₄) ⧸ I :=
    eval₂Hom τ₀ (fun i => Ideal.Quotient.mk I (C r * MvPolynomial.X i))
  have hT₀ : ∀ b₀ a₀, Ideal.Quotient.mk I a₀ = τ₀ b₀ → Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π' => X.T₄ π' b₀) a₀ := by
    intro b₀ a₀ h
    exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (X.h₄.hf b₀ (Subring.inclusion h34 b₀) rfl) (Ideal.Quotient.eq.1 h.symm)
  have hz : ∀ l, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π' => z π' l) (C r * MvPolynomial.X l) := by
    intro l
    have := Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (I := I) (F := Ω) (C r)) hy) (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (MvPolynomial.X l))
    exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem this (by simp)
  have hTm : ∀ P a₀, Ideal.Quotient.mk I a₀ = τ P → Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π' => Tm π' P) a₀ := fun P a₀ h =>
    Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_eval₂ X.T₄ τ₀ hT₀ z (fun l => C r * MvPolynomial.X l) hz P a₀ h
  have hJ : ∀ P ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (chartSubring X.C₃) X.e, τ P = 0 := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      rw [show τ (C c) = τ₀ c from eval₂_C _ _ _]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨Subring.inclusion h34 c, hc, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [RingHom.map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]
  have hComp := (Desingularization.HenselianFunctions.henselian_function_axioms.2.2.2 (MvPolynomial (Fin X.e) (chartSubring X.C₄)) Ω I) _ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (chartSubring X.C₃) X.e) Tm τ hTm hJ
  have hG := hComp.2 (fun χ => X.T₃ false χ b) (C (Subring.inclusion h23 b)) (C b') ((X.h₃ false).hf b _ rfl) (by
    rw [show τ (C (Subring.inclusion h23 b)) = τ₀ (Subring.inclusion h23 b) from eval₂_C _ _ _]
    show _ = Ideal.Quotient.mk I (C (Subring.inclusion h34 (Subring.inclusion h23 b)))
    congr 2
    exact Subtype.ext hbb.symm)
  have hF : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π' : MvPolynomial (Fin X.e) (chartSubring X.C₄) →+* Ω => π' (C b')) (C b') := Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _
  obtain ⟨⟨P, hP⟩, hGs⟩ := ExistsLetterExtension.hasGaussPointsOverValuation_of_largeField hB K X.C₁
  obtain ⟨s₀, hs₀⟩ := hGs P hP X.e
  let π₀ := Desingularization.HenselianFunctions.evalPoint (restrictPoint P (chartSubring X.C₄)) fun l => P (X.ν₄ : K) * s₀ l
  have hadm0 : Desingularization.HenselianFunctions.IsAdmissible I π₀ := by
    refine HenselianExtensionMap.isAdmissible_evalPoint_of_norm_le_one (chartSubring X.C₄) _ (fun r => ⟨?_, fun h => ?_⟩) _ (fun l => ?_)
    · have : ‖P (r : K)‖₊ ≤ 1 := (hP r).trans_le (chartSubring_le_integer X.C₄ r.2)
      exact_mod_cast this
    · have : ‖P (r : K)‖₊ < 1 := (hP r).trans_lt h
      exact_mod_cast this
    · rw [norm_mul]
      have : ‖P (X.ν₄ : K)‖₊ ≤ 1 := (hP _).trans_le (chartSubring_le_integer X.C₄ X.ν₄.2)
      exact mul_le_one₀ (by exact_mod_cast this) (norm_nonneg _) (hs₀.1 l)
  have hinj : Function.Injective π₀ := evalPoint_injective hs₀ (chartSubring X.C₄) (chartSubring_le_integer X.C₄) X.ν₄ hν4K
  have hzT : ∀ (ρ₀ : chartSubring X.C₄ →+* Ω) (σ : Fin X.e → Ω), Desingularization.HenselianFunctions.IsAdmissible I (Desingularization.HenselianFunctions.evalPoint ρ₀ fun i => ρ₀ X.ν₄ * σ i) →
      z (Desingularization.HenselianFunctions.evalPoint ρ₀ fun i => ρ₀ X.ν₄ * σ i) = fun i => X.T₄ (Desingularization.HenselianFunctions.evalPoint ρ₀ fun i => ρ₀ X.ν₄ * σ i) X.ν₃ * σ i := by
    intro ρ₀ σ hadm
    funext i
    rw [hyT _ hadm]
    simp only [z, Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C, eval₂Hom_X']
    rw [← hrν, map_mul]
    ring
  set P' := X.Θ.act P s₀ with hP'
  have hP'iso : IsPointOverValuation v P' := HenselianExtensionMap.isPointOverValuation_act X.Θ hP hs₀.1
  have h0 : (fun π' => X.T₃ false (Tm π') b) π₀ = (fun π' : MvPolynomial (Fin X.e) (chartSubring X.C₄) →+* Ω => π' (C b')) π₀ := by
    have e4 : X.T₄ π₀ = restrictPoint P' (chartSubring X.C₃) := X.h₄.act P s₀ hP hs₀.1
    have ez : z π₀ = fun l => P' (X.ν₃ : K) * s₀ l := by
      have h1 := hzT (restrictPoint P (chartSubring X.C₄)) s₀ hadm0
      change z π₀ = fun i => X.T₄ π₀ X.ν₃ * s₀ i at h1
      rw [h1, e4]
      rfl
    have e3 := (X.h₃ false).act P' s₀ hP'iso hs₀.1
    simp only [Tm]
    rw [ez, e4, e3]
    rw [show π₀ (C b') = P (b' : K) from eval₂Hom_C _ _ _]
    show ((if false = true then X.Θ else X.Θi).act P' s₀) (b : K) = P (b' : K)
    rw [if_neg Bool.false_ne_true, hP', hInv P hP s₀ hs₀.1, hbb]
  have key := ExistsChartTowerInvertingActions.isHenselianFunction_eq_of_eq_at_injective v (chartSubring X.C₄) (chartSubring_le_integer X.C₄) hn4 ⟨_, hG⟩ ⟨_, hF⟩ π₀ hadm0 hinj h0
  let π' := Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₄ * s i
  have hadm : Desingularization.HenselianFunctions.IsAdmissible I π' := by
    refine HenselianExtensionMap.isAdmissible_evalPoint_of_norm_le_one (chartSubring X.C₄) π (fun f => ⟨hπ.1 f, fun h => hπ.2 f (Ideal.subset_span ?_)⟩) _ hs
    show ‖((f : K) : Ω)‖ < 1
    have : ‖((f : K) : Ω)‖₊ < 1 := h
    exact_mod_cast this
  have := key π' hadm
  simp only [Tm] at this
  rw [hzT π s hadm] at this
  simpa [π', Desingularization.HenselianFunctions.evalPoint] using this

theorem towerExtensionInverse : TowerExtensionInverse (X := X) := by
  intro hB hCS hAC hk hK hga π hπ s hs b b' hbb
  have := hCS
  have := hAC
  have := hk
  exact thirdExtensionMap_evalPoint_eq_of_inverseLaw (Desingularization.SemistableReduction.SingularLocusIdeals.InverseLaw.inverseLaw_of_isGaussTuple hB hK hga) hB π hπ s hs b b' hbb

end Desingularization.SemistableReduction.FormalFlows.TowerExtensions
