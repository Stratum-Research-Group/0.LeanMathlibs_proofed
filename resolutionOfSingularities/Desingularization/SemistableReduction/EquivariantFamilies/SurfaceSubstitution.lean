import Desingularization.SemistableReduction.StableCharts.SpecializationChart
import Desingularization.SemistableReduction.StableCharts.BaseEmbeddingValueGroup
import Desingularization.SemistableReduction.StableCharts.RestrictedPowerSeriesGaussNorm
import Desingularization.SemistableReduction.StableCharts.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.StableCharts.HenselianValuesInHenselization
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.SecondExtensionExpansion
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.PushedEmbedding

section
variable {A B : Type u} [CommRing A] [CommRing B] {F : Type u} [NormedField F] [IsUltrametricDist F]
  [CompleteSpace F]

theorem isHenselianFunctionWithResidue_comp {I : Ideal A} {J : Ideal B} (lam : B →+* A) (hlam : J.map lam ≤ I)
    {f : (B →+* F) → F} {b₀ : B} (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue J f b₀) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π => f (π.comp lam)) (lam b₀) := by
  refine (Desingularization.HenselianFunctions.IsHenselianFunction.henselianFunctionComp_of_completeSpace (A := A) (F := F) (I := I) B J (fun π => π.comp lam)
    ((Ideal.Quotient.mk I).comp lam) ?_ ?_).2 f b₀ (lam b₀) hf rfl
  · intro b a0 ha
    exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (lam b)) (Ideal.Quotient.eq.1 ha.symm)
  · intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hlam (Ideal.mem_map_of_mem lam hb))
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1}

def constantInChartSubring (C : MonomialChart (normValuation Ω) K) (c : k) : chartSubring C :=
  ⟨algebraMap k K c, by
    show ((algebraMap k K c : K) : Ω) ∈ C.R
    simpa using C.R.algebraMap_mem c⟩

theorem coe_constantInChartSubring (C : MonomialChart (normValuation Ω) K) (c : k) : (((constantInChartSubring C c : chartSubring C) : K) : Ω) = algebraMap k Ω c := by
  simp [constantInChartSubring]

noncomputable def constantsToChartSubring (C : MonomialChart (normValuation Ω) K) : k →+* chartSubring C where
  toFun := constantInChartSubring C
  map_one' := Subtype.ext (by simp [constantInChartSubring])
  map_mul' x y := Subtype.ext (by simp [constantInChartSubring])
  map_zero' := Subtype.ext (by simp [constantInChartSubring])
  map_add' x y := Subtype.ext (by simp [constantInChartSubring])

theorem constantsToChartSubring_apply (C : MonomialChart (normValuation Ω) K) (c : k) : constantsToChartSubring C c = constantInChartSubring C c := rfl

noncomputable def surfaceSubstitution (C : MonomialChart (normValuation Ω) K) {e : ℕ} (c : Fin e → Polynomial k) :
    MvPolynomial (Fin e) (chartSubring C) →+* MvPolynomial (Fin 2) (chartSubring C) :=
  eval₂Hom MvPolynomial.C fun i => Polynomial.eval₂ (MvPolynomial.C.comp (constantsToChartSubring C)) (X 1) (c i) * X 0

theorem map_surfaceSubstitution_le_maximalIdealMvPolynomial (C : MonomialChart (normValuation Ω) K) {e : ℕ} (c : Fin e → Polynomial k) :
    (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring C) e).map (surfaceSubstitution C c) ≤ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring C) 2 := by
  rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  exact Ideal.subset_span ⟨r, hr, by simp [surfaceSubstitution]⟩

theorem evalPoint_comp_surfaceSubstitution (C : MonomialChart (normValuation Ω) K) {e : ℕ} (c : Fin e → Polynomial k) (t ω : Ω) :
    (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring C)) ![t, ω]).comp (surfaceSubstitution C c) =
      Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring C)) fun i => Polynomial.aeval ω (c i) * t := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [surfaceSubstitution, Desingularization.HenselianFunctions.evalPoint]
  · intro i
    simp only [surfaceSubstitution, Desingularization.HenselianFunctions.evalPoint, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, eval₂_mul]
    rw [show eval₂ (restrictPoint K.val (chartSubring C)) ![t, ω] (Polynomial.eval₂ (MvPolynomial.C.comp (constantsToChartSubring C)) (X 1) (c i)) =
      (eval₂Hom (restrictPoint K.val (chartSubring C)) ![t, ω]) (Polynomial.eval₂ (MvPolynomial.C.comp (constantsToChartSubring C)) (X 1) (c i)) from rfl,
      Polynomial.hom_eval₂]
    congr 1
    rw [Polynomial.aeval_def]
    congr 1
    · ext x; simp [restrictPoint_apply, constantsToChartSubring_apply, coe_constantInChartSubring]
    · simp

end Desingularization.SemistableReduction.EquivariantActions.SecondExtensionExpansion

namespace Desingularization.SemistableReduction.EquivariantActions.SecondExtensionExpansion
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem firstChart_le_secondChart (X : ChartTowerData p K a FF ℓA) : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1

def toSecondChart (X : ChartTowerData p K a FF ℓA) (b : chartSubring X.C₁) : chartSubring X.C₂ := ⟨(b : K), firstChart_le_secondChart X b.2⟩

theorem secondExtensionMap_evalPoint_zero (X : ChartTowerData p K a FF ℓA) :
    X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₂)) 0) = restrictPoint (X.Θ.act K.val 0) (chartSubring X.C₁) := by
  have hact := (X.h₂ true).act K.val 0 (fun f => rfl) (fun l => by simp)
  have e0 : (fun l => K.val (X.ν₂ : K) * (0 : Fin X.e → Ω) l) = (0 : Fin X.e → Ω) := by funext; simp
  rw [e0] at hact
  simpa using hact

theorem exists_hasSum_secondExtensionMap_powerSeries [CompleteSpace Ω] (hL : HenselianValuesMemHenselization k Ω) (X : ChartTowerData p K a FF ℓA) (c : Fin X.e → Polynomial k)
    (b : chartSubring X.C₁) :
    ∃ γ : (Fin 2 →₀ ℕ) → Ω, (∀ d, γ d ∈ closure (K : Set Ω)) ∧ Tendsto γ cofinite (𝓝 0) ∧
      ∀ t ω : Ω, ‖t‖ ≤ 1 → ‖ω‖ ≤ 1 →
        HasSum (fun d => γ d * ∏ i, ![t, ω] i ^ d i)
          (X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₂)) fun i => Polynomial.aeval ω (c i) * t) b) := by
  have hf := (X.h₂ true).hf b (toSecondChart X b) rfl
  have hg := isHenselianFunctionWithResidue_comp (surfaceSubstitution X.C₂ c) (map_surfaceSubstitution_le_maximalIdealMvPolynomial X.C₂ c) hf
  rw [maximalIdealMvPolynomial_eq_map_smallNormIdeal] at hg
  obtain ⟨cc, hc1, hc2⟩ := henselianFunctionsAreRestrictedPowerSeries (chartSubring X.C₂) (smallNormIdeal X.C₂) Ω 2 _ _ hg
  obtain ⟨-, ht, hs⟩ := hc2 _ (isAdmissible_restrictPoint X.C₂)
  refine ⟨fun d => cc (restrictPoint K.val (chartSubring X.C₂)) d, fun d => ?_, ht, fun t ω ht1 hω1 => ?_⟩
  · have := (hL K X.C₂ (chartSubring X.C₂) (smallNormIdeal X.C₂) (fun π => cc π d) _ (restrictPoint K.val (chartSubring X.C₂))
      (hc1 _) (fun z => mem_localHenselization_of_mem_localRing X.C₂ (coe_chartSubring_mem_localRing X.C₂ z)) (fun z hz => norm_lt_one_of_mem_smallNormIdeal X.C₂ z hz)).1
    exact localHenselization_subset_closure X.C₂ this
  · have h := hs ![t, ω] (fun i => by fin_cases i <;> simpa)
    have e2 : eval₂Hom (restrictPoint K.val (chartSubring X.C₂)) ![t, ω] = Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₂)) ![t, ω] := rfl
    rw [e2, evalPoint_comp_surfaceSubstitution] at h
    exact h

end Desingularization.SemistableReduction.EquivariantActions.SecondExtensionExpansion
