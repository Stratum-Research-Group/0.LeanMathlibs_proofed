import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ThirdChartCenterRing
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem normValuation_algebraMap_eq_one (hB : IsLargeHahnField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc0 => by
  ext; simpa using hB.triv c hc0

theorem exists_subalgebra_eq_localHenselization (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k) {L : IntermediateField k Ω} {κ : Subfield Ω} (C : ValuationChart (normValuation Ω) L)
    (hG : C.IsCenterOfFiniteType κ) :
    ∃ S : Subalgebra k Ω, (S : Set Ω) = localHenselization κ (normValuation Ω) C.R ∧ C.R ≤ S ∧ (∀ f ∈ S, ‖f‖ ≤ 1) ∧
      ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S := by
  have := hc; have := hΩ; have := hk
  obtain ⟨S, hS, hRS, h1, hinv⟩ := (HahnFieldRefinements.chartHenselizationClosed (normValuation_algebraMap_eq_one hB) κ L C hG).1
  refine ⟨S, hS, hRS, fun f hf => ?_, fun f hf hn => hinv f hf ?_⟩
  · have := h1 f hf; rw [normValuation_eq_nnnorm] at this; exact_mod_cast this
  · rw [normValuation_eq_nnnorm]; exact NNReal.eq (by rw [coe_nnnorm]; exact hn)

noncomputable def inversePoint (Y : PushedValuationWithFamilies X) (w : Fin X.e → Ω) : MvPolynomial (Fin X.e) (centerSubring X.C₃) →+* Ω :=
  Desingularization.HenselianFunctions.evalPoint (X.T₄ (pointAtParameter Y w)) fun i => X.T₄ (pointAtParameter Y w) X.ν₃ * parameterDivUnit Y w i

theorem secondChart_mem_localHenselization_of_isSpecializationAt (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k)
    (hTowerExtensionInverse : ThetaInverseExtensionComp (X := X)) (hV : IsValuedFunctionFieldOverGround κg K) (hGa : IsGaussTuple (normValuation Ω) K.val a 1) {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ) {C' : ValuationChart (normValuation Ω) ϑ.fieldRange}
    (hGC : C'.IsCenterOfFiniteType (movedGround κg ϑ)) (hChartImageMem : ∀ (b : centerSubring X.C₃) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) → ϑ f ∈ C'.R)
    (hNu : ∀ i, ϑ (ofBaseField Z (X.ν₃ : K)) * parameterDivUnit Y (constantsAtRatio Z j c) i ∈ C'.R) :
    (∀ b : centerSubring X.C₂, ((b : K) : Ω) ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) ∧
    (∀ b : centerSubring X.C₂, X.C₂.IsMonomial ((b : K) : Ω) → ∃ y, y ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧ ‖y‖ = 1 ∧
      ((b : K) : Ω) = ϑ (ofBaseField Z (b : K)) * y) ∧
    ((∀ b : centerSubring X.C₃, ‖((b : K) : Ω)‖ < 1 → ϑ (ofBaseField Z (b : K)) / ∏ i, C'.x i ∈ C'.R) →
      ∀ b : centerSubring X.C₂, (((b : K) : Ω) - ϑ (ofBaseField Z (b : K))) / ∏ i, C'.x i ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) := by
  have := hc; have := hΩ; have := hk
  obtain ⟨S, hS, hRS, hS1, hSinv⟩ := exists_subalgebra_eq_localHenselization hB hc hΩ hk C' hGC
  have hSl : ∀ x, x ∈ S → x ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R := fun x hx => by rw [← hS]; exact hx
  have hHenselValues := henselianFunctionValuesMemHenselization (k := k) (Ω := Ω) (normValuation_algebraMap_eq_one hB)
  have hth : ∀ r : centerSubring X.C₃, X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) r = ϑ (ofBaseField Z (r : K)) := fun r =>
    (apply_eq_fourthPointMap_of_isSpecialisationAt hB hc hΩ hk hj hϑ r (ofBaseField Z (r : K)) rfl).symm
  have hcoef : ∀ r : centerSubring X.C₃, X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) r ∈ S := fun r => by
    rw [hth]; exact hRS (hChartImageMem r _ rfl)
  have hpar : ∀ i, X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) X.ν₃ * parameterDivUnit Y (constantsAtRatio Z j c) i ∈ S := fun i => by
    rw [hth]; exact hRS (hNu i)
  have hπS : ∀ z, inversePoint Y (constantsAtRatio Z j c) z ∈ S := fun z => MvPolynomial.eval₂_mem (fun d _ => hcoef _) hpar
  have hπI : ∀ z ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₃) X.e, ‖inversePoint Y (constantsAtRatio Z j c) z‖ < 1 := by
    intro z hz
    refine Submodule.span_induction (fun q hq => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
    · obtain ⟨r, hr, rfl⟩ := hq
      simp only [inversePoint, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]
      have hr' : ‖((r : K) : Ω)‖ < 1 := by
        have : normValuation Ω ((r : K) : Ω) < 1 := hr
        rw [normValuation_eq_nnnorm] at this; exact_mod_cast this
      have hcl := (norm_fourthPointMap_constantsAtRatio_sub_lt_one (Y := Y) hB hc hΩ hj c r).1
      have := IsUltrametricDist.norm_add_le_max (X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) r - ((r : K) : Ω)) ((r : K) : Ω)
      rw [sub_add_cancel] at this
      exact lt_of_le_of_lt this (max_lt hcl hr')
    · simp
    · rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
    · rw [smul_eq_mul, map_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hS1 _ (hπS q))) hx
  have hlk := GroundSubfield.exists_surjective_near_evalPoint (GroundSubfield.groundComapSubfield_le_centerSubring_thirdChart X) (X.T₄ (pointAtParameter Y (constantsAtRatio Z j c))) (fun i => X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) X.ν₃ * parameterDivUnit Y (constantsAtRatio Z j c) i)
    (movedGround κg ϑ) (fun r hr => by rw [hth]; exact ⟨ofBaseField Z (r : K), hr, rfl⟩) (by
      rintro _ ⟨r, hr, rfl⟩
      refine ⟨⟨⟨r, X.mem_of_mem_ground _ hr⟩, GroundSubfield.groundComapSubfield_le_centerSubring_thirdChart X hr⟩, hr, ?_⟩
      rw [hth]; rfl)
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₃) X.e) (inversePoint Y (constantsAtRatio Z j c)) := ⟨fun a => hS1 _ (hπS a), hπI⟩
  have hinv : ∀ b : centerSubring X.C₂, X.T₃ false (inversePoint Y (constantsAtRatio Z j c)) b = ((b : K) : Ω) := fun b =>
    hTowerExtensionInverse hB hc hΩ hk hV hGa (identityPoint X) isAdmissible_span_norm_lt_one_identityPoint (parameterDivUnit Y (constantsAtRatio Z j c)) (fun i => norm_mul_parameterDivUnit_le_one (norm_constantsAtRatio_le_one hB Z hj c) i X.ν_le.2.2) b
      ⟨b, (X.h₃ true).le.1.1.trans X.h₄.le.1.1 b.2⟩ rfl
  let b3 : centerSubring X.C₂ → centerSubring X.C₃ := fun b => ⟨b, (X.h₃ false).le.1.1 b.2⟩
  have hval : ∀ b : centerSubring X.C₂, inversePoint Y (constantsAtRatio Z j c) (MvPolynomial.C (b3 b)) = ϑ (ofBaseField Z (b : K)) := fun b => by
    simp only [inversePoint, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; exact hth (b3 b)
  refine ⟨fun b => ?_, fun b hb => ?_, fun hM b => ?_⟩
  · have := (hHenselValues _ ϑ.fieldRange C' hGC _ _ _ (fun π => X.T₃ false π b) (MvPolynomial.C (b3 b)) (inversePoint Y (constantsAtRatio Z j c))
      (GroundSubfield.isPresentedFunctionWithResidue_thirdChart X false b (b3 b) rfl) (fun z => hSl _ (hπS z)) hπI hlk).1
    rw [hinv] at this; exact this
  · obtain ⟨y, hy, hyT⟩ := GroundSubfield.exists_unit_factorization_thirdChart X false b (b3 b) rfl hb
    have h1 := hHenselValues _ ϑ.fieldRange C' hGC _ _ _ y 1 (inversePoint Y (constantsAtRatio Z j c)) hy (fun z => hSl _ (hπS z)) hπI hlk
    have h2 := IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hy (inversePoint Y (constantsAtRatio Z j c)) hadm
    rw [map_one] at h2
    refine ⟨y (inversePoint Y (constantsAtRatio Z j c)), h1.1, norm_eq_one_of_norm_sub_lt_one norm_one h2.1, ?_⟩
    rw [← hinv b, hyT _ hadm, hval]
  · have hne : ∏ i, C'.x i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => C'.valIndep.1 i)
    have hIμ : ∀ z ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₃) X.e, inversePoint Y (constantsAtRatio Z j c) z / ∏ i, C'.x i ∈ S := by
      intro z hz
      refine Submodule.span_induction (fun q hq => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
      · obtain ⟨r, hr, rfl⟩ := hq
        simp only [inversePoint, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]
        have hr' : ‖((r : K) : Ω)‖ < 1 := by
          have : normValuation Ω ((r : K) : Ω) < 1 := hr
          rw [normValuation_eq_nnnorm] at this; exact_mod_cast this
        rw [hth]; exact hRS (hM r hr')
      · simp
      · rw [map_add, add_div]; exact add_mem hx hy
      · rw [smul_eq_mul, map_mul, mul_div_assoc]; exact mul_mem (hπS q) hx
    have := (hHenselValues _ ϑ.fieldRange C' hGC _ _ _ (fun π => X.T₃ false π b) (MvPolynomial.C (b3 b)) (inversePoint Y (constantsAtRatio Z j c))
      (GroundSubfield.isPresentedFunctionWithResidue_thirdChart X false b (b3 b) rfl) (fun z => hSl _ (hπS z)) hπI hlk).2 _ hne (fun z hz => hSl _ (hIμ z hz))
    rw [hinv, hval] at this; exact this

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
