import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ThirdChartNormPreservation
import Desingularization.SemistableReduction.StableCharts.NormValuationCase
import Desingularization.SemistableReduction.StableCharts.HenselianValuesInHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
namespace ProductChartMemLocalHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem normValuation_algebraMap_eq_one (hB : LargeField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc0 => by
  ext; simpa using hB.triv c hc0

theorem exists_subalgebra_eq_localHenselization (hB : LargeField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.PerfectBaseField k) {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) :
    ∃ S : Subalgebra k Ω, (S : Set Ω) = localHenselization (normValuation Ω) C.R ∧ C.R ≤ S ∧ (∀ f ∈ S, ‖f‖ ≤ 1) ∧
      ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S := by
  have := hc; have := hΩ; have := hk
  obtain ⟨S, hS, hRS, h1, hinv⟩ := (NormValuationDescent.chartHenselizationClosed_normValuation (normValuation_algebraMap_eq_one hB) L C).1
  refine ⟨S, hS, hRS, fun f hf => ?_, fun f hf hn => hinv f hf ?_⟩
  · have := h1 f hf; rw [normValuation_apply] at this; exact_mod_cast this
  · rw [normValuation_apply]; exact NNReal.eq (by rw [coe_nnnorm]; exact hn)

noncomputable def thirdChartInversePoint (Y : PushedValuation X) (w : Fin X.e → Ω) : MvPolynomial (Fin X.e) (chartSubring X.C₃) →+* Ω :=
  Desingularization.HenselianFunctions.evalPoint (X.T₄ (fourthChartPointOfElems Y w)) fun i => X.T₄ (fourthChartPointOfElems Y w) X.ν₃ * elemParam Y w i

theorem secondChart_mem_localHenselization_of_thirdChart (hB : LargeField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.PerfectBaseField k)
    (hTowerExtensionInverse : TowerExtensionInverse (X := X)) (hV : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) (hGa : IsGaussTuple (normValuation Ω) K.val a 1) {Z : LaterGaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecializationMap Z j c ϑ) {C' : MonomialChart (normValuation Ω) ϑ.fieldRange}
    (hChartImageMem : ∀ (b : chartSubring X.C₃) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) → ϑ f ∈ C'.R)
    (hNu : ∀ i, ϑ (ofBase Z (X.ν₃ : K)) * elemParam Y (polynomialConstants Z j c) i ∈ C'.R) :
    (∀ b : chartSubring X.C₂, ((b : K) : Ω) ∈ localHenselization (normValuation Ω) C'.R) ∧
    (∀ b : chartSubring X.C₂, X.C₂.IsMonomial ((b : K) : Ω) → ∃ y, y ∈ localHenselization (normValuation Ω) C'.R ∧ ‖y‖ = 1 ∧
      ((b : K) : Ω) = ϑ (ofBase Z (b : K)) * y) ∧
    ((∀ b : chartSubring X.C₃, ‖((b : K) : Ω)‖ < 1 → ϑ (ofBase Z (b : K)) / ∏ i, C'.x i ∈ C'.R) →
      ∀ b : chartSubring X.C₂, (((b : K) : Ω) - ϑ (ofBase Z (b : K))) / ∏ i, C'.x i ∈ localHenselization (normValuation Ω) C'.R) := by
  have := hc; have := hΩ; have := hk
  obtain ⟨S, hS, hRS, hS1, hSinv⟩ := exists_subalgebra_eq_localHenselization hB hc hΩ hk C'
  have hSl : ∀ x, x ∈ S → x ∈ localHenselization (normValuation Ω) C'.R := fun x hx => by rw [← hS]; exact hx
  have hHenselValues := henselianValuesMemHenselization_of_isAlgClosed (k := k) (Ω := Ω) (normValuation_algebraMap_eq_one hB)
  have hth : ∀ r : chartSubring X.C₃, X.T₄ (fourthChartPointOfElems Y (polynomialConstants Z j c)) r = ϑ (ofBase Z (r : K)) := fun r =>
    (specializationMap_apply_eq_fourthExtensionMap hB hc hΩ hk hj hϑ r (ofBase Z (r : K)) rfl).symm
  have hcoef : ∀ r : chartSubring X.C₃, X.T₄ (fourthChartPointOfElems Y (polynomialConstants Z j c)) r ∈ S := fun r => by
    rw [hth]; exact hRS (hChartImageMem r _ rfl)
  have hpar : ∀ i, X.T₄ (fourthChartPointOfElems Y (polynomialConstants Z j c)) X.ν₃ * elemParam Y (polynomialConstants Z j c) i ∈ S := fun i => by
    rw [hth]; exact hRS (hNu i)
  have hπS : ∀ z, thirdChartInversePoint Y (polynomialConstants Z j c) z ∈ S := fun z => MvPolynomial.eval₂_mem (fun d _ => hcoef _) hpar
  have hπI : ∀ z ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₃) X.e, ‖thirdChartInversePoint Y (polynomialConstants Z j c) z‖ < 1 := by
    intro z hz
    refine Submodule.span_induction (fun q hq => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
    · obtain ⟨r, hr, rfl⟩ := hq
      simp only [thirdChartInversePoint, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]
      have hr' : ‖((r : K) : Ω)‖ < 1 := by
        have : normValuation Ω ((r : K) : Ω) < 1 := hr
        rw [normValuation_apply] at this; exact_mod_cast this
      have hcl := (norm_fourthExtensionMap_polynomialConstants_sub_lt_one (Y := Y) hB hc hΩ hj c r).1
      have := IsUltrametricDist.norm_add_le_max (X.T₄ (fourthChartPointOfElems Y (polynomialConstants Z j c)) r - ((r : K) : Ω)) ((r : K) : Ω)
      rw [sub_add_cancel] at this
      exact lt_of_le_of_lt this (max_lt hcl hr')
    · simp
    · rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
    · rw [smul_eq_mul, map_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hS1 _ (hπS q))) hx
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₃) X.e) (thirdChartInversePoint Y (polynomialConstants Z j c)) := ⟨fun a => hS1 _ (hπS a), hπI⟩
  have hinv : ∀ b : chartSubring X.C₂, X.T₃ false (thirdChartInversePoint Y (polynomialConstants Z j c)) b = ((b : K) : Ω) := fun b =>
    hTowerExtensionInverse hB hc hΩ hk hV hGa (fourthChartIdPoint X) isAdmissible_span_norm_lt_one_fourthChartIdPoint (elemParam Y (polynomialConstants Z j c)) (fun i => norm_mul_elemParam_le_one (norm_polynomialConstants_le_one hB Z hj c) i X.ν_le.2.2) b
      ⟨b, (X.h₃ true).le.1.1.trans X.h₄.le.1.1 b.2⟩ rfl
  let b3 : chartSubring X.C₂ → chartSubring X.C₃ := fun b => ⟨b, (X.h₃ false).le.1.1 b.2⟩
  have hval : ∀ b : chartSubring X.C₂, thirdChartInversePoint Y (polynomialConstants Z j c) (MvPolynomial.C (b3 b)) = ϑ (ofBase Z (b : K)) := fun b => by
    simp only [thirdChartInversePoint, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; exact hth (b3 b)
  refine ⟨fun b => ?_, fun b hb => ?_, fun hM b => ?_⟩
  · have := (hHenselValues ϑ.fieldRange C' _ _ (fun π => X.T₃ false π b) (MvPolynomial.C (b3 b)) (thirdChartInversePoint Y (polynomialConstants Z j c))
      ((X.h₃ false).hf b (b3 b) rfl) (fun z => hSl _ (hπS z)) hπI).1
    rw [hinv] at this; exact this
  · obtain ⟨y, hy, hyT⟩ := (X.h₃ false).unit b (b3 b) rfl hb
    have h1 := hHenselValues ϑ.fieldRange C' _ _ y 1 (thirdChartInversePoint Y (polynomialConstants Z j c)) hy (fun z => hSl _ (hπS z)) hπI
    have h2 := (Desingularization.HenselianFunctions.henselian_function_axioms.2.1 (MvPolynomial (Fin X.e) (chartSubring X.C₃)) Ω
      (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₃) X.e)).2.2.2.2.1 _ _ hy (thirdChartInversePoint Y (polynomialConstants Z j c)) hadm
    rw [map_one] at h2
    refine ⟨y (thirdChartInversePoint Y (polynomialConstants Z j c)), h1.1, norm_eq_one_of_norm_sub_lt_one norm_one h2.1, ?_⟩
    rw [← hinv b, hyT _ hadm, hval]
  · have hne : ∏ i, C'.x i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => C'.valIndep.1 i)
    have hIμ : ∀ z ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₃) X.e, thirdChartInversePoint Y (polynomialConstants Z j c) z / ∏ i, C'.x i ∈ S := by
      intro z hz
      refine Submodule.span_induction (fun q hq => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
      · obtain ⟨r, hr, rfl⟩ := hq
        simp only [thirdChartInversePoint, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]
        have hr' : ‖((r : K) : Ω)‖ < 1 := by
          have : normValuation Ω ((r : K) : Ω) < 1 := hr
          rw [normValuation_apply] at this; exact_mod_cast this
        rw [hth]; exact hRS (hM r hr')
      · simp
      · rw [map_add, add_div]; exact add_mem hx hy
      · rw [smul_eq_mul, map_mul, mul_div_assoc]; exact mul_mem (hπS q) hx
    have := (hHenselValues ϑ.fieldRange C' _ _ (fun π => X.T₃ false π b) (MvPolynomial.C (b3 b)) (thirdChartInversePoint Y (polynomialConstants Z j c))
      ((X.h₃ false).hf b (b3 b) rfl) (fun z => hSl _ (hπS z)) hπI).2 _ hne (fun z hz => hSl _ (hIμ z hz))
    rw [hinv, hval] at this; exact this

end ProductChartMemLocalHenselization
end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
