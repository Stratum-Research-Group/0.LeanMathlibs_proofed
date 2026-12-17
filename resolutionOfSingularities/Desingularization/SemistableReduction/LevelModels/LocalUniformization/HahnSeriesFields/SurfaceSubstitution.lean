import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.Specializations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussNormRestrictedSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionValuesInHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding

section
variable {A B : Type u} [CommRing A] [CommRing B] {F : Type u} [NormedField F] [IsUltrametricDist F]
  [CompleteSpace F]

theorem isHenselianFunctionWithResidue_comp {I : Ideal A} {J : Ideal B} (lam : B →+* A) (hlam : J.map lam ≤ I)
    {f : (B →+* F) → F} {b₀ : B} (hf : IsHenselianFunctionWithResidue J f b₀) :
    IsHenselianFunctionWithResidue I (fun π => f (π.comp lam)) (lam b₀) := by
  refine (IsHenselianFunction.henselianFunctionComp (A := A) (F := F) (I := I) B J (fun π => π.comp lam)
    ((Ideal.Quotient.mk I).comp lam) ?_ ?_).2 f b₀ (lam b₀) hf rfl
  · intro b a0 ha
    exact IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (IsHenselianFunction.isHenselianFunctionWithResidue_apply (lam b)) (Ideal.Quotient.eq.1 ha.symm)
  · intro b hb
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hlam (Ideal.mem_map_of_mem lam hb))
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1}

noncomputable def groundValuationRingToChartSubring (C : ValuationChart (normValuation Ω) K) : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω) →+* chartSubring C :=
  ((algebraMap k K).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)).subtype).codRestrict (chartSubring C) fun c =>
    show ((algebraMap k K (c : k) : K) : Ω) ∈ C.R from C.R.algebraMap_mem c

theorem coe_groundValuationRingToChartSubring (C : ValuationChart (normValuation Ω) K) (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) :
    (((groundValuationRingToChartSubring C c : chartSubring C) : K) : Ω) = algebraMap k Ω (c : k) := rfl

noncomputable def polynomialToGroundValuationRing (q : Polynomial k) (h : ∀ n, ‖algebraMap k Ω (q.coeff n)‖ ≤ 1) :
    Polynomial (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) :=
  q.toSubring (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) fun x hx => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    have h2 : ‖algebraMap k Ω (q.coeff n)‖₊ ≤ 1 := by exact_mod_cast h n
    exact h2

theorem map_polynomialToGroundValuationRing (q : Polynomial k) (h : ∀ n, ‖algebraMap k Ω (q.coeff n)‖ ≤ 1) :
    (polynomialToGroundValuationRing q h).map (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)).subtype = q := Polynomial.map_toSubring _ _ _

noncomputable def surfaceSubstitution (C : ValuationChart (normValuation Ω) K) {e : ℕ} (c : Fin e → Polynomial k)
    (hc : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) :
    MvPolynomial (Fin e) (chartSubring C) →+* MvPolynomial (Fin 2) (chartSubring C) :=
  eval₂Hom MvPolynomial.C fun i => Polynomial.eval₂ (MvPolynomial.C.comp (groundValuationRingToChartSubring C)) (X 1) (polynomialToGroundValuationRing (c i) (hc i)) * X 0

theorem map_extendedMaximalIdeal_surfaceSubstitution_le (C : ValuationChart (normValuation Ω) K) {e : ℕ} (c : Fin e → Polynomial k)
    (hc : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) :
    (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring C) e).map (surfaceSubstitution C c hc) ≤ extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring C) 2 := by
  rw [extendedMaximalIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  exact Ideal.subset_span ⟨r, hr, by simp [surfaceSubstitution]⟩

theorem evalPoint_comp_surfaceSubstitution (C : ValuationChart (normValuation Ω) K) {e : ℕ} (c : Fin e → Polynomial k)
    (hc : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (t ω : Ω) :
    (evalPoint (restrictPoint K.val (chartSubring C)) ![t, ω]).comp (surfaceSubstitution C c hc) =
      evalPoint (restrictPoint K.val (chartSubring C)) fun i => Polynomial.aeval ω (c i) * t := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [surfaceSubstitution, evalPoint]
  · intro i
    simp only [surfaceSubstitution, evalPoint, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, eval₂_mul]
    rw [show eval₂ (restrictPoint K.val (chartSubring C)) ![t, ω] (Polynomial.eval₂ (MvPolynomial.C.comp (groundValuationRingToChartSubring C)) (X 1) (polynomialToGroundValuationRing (c i) (hc i))) =
      (eval₂Hom (restrictPoint K.val (chartSubring C)) ![t, ω]) (Polynomial.eval₂ (MvPolynomial.C.comp (groundValuationRingToChartSubring C)) (X 1) (polynomialToGroundValuationRing (c i) (hc i))) from rfl,
      Polynomial.hom_eval₂]
    congr 1
    conv_rhs => rw [Polynomial.aeval_def, ← map_polynomialToGroundValuationRing (c i) (hc i), Polynomial.eval₂_map]
    congr 1
    · ext x; simp [restrictPoint_apply, coe_groundValuationRingToChartSubring]
    · simp

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1}

theorem firstChart_ring_le_secondChart_ring (X : ChartTower p K a FF ℓA) : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1

def liftToSecondChart (X : ChartTower p K a FF ℓA) (b : chartSubring X.C₁) : chartSubring X.C₂ := ⟨(b : K), firstChart_ring_le_secondChart_ring X b.2⟩

theorem secondExtension_evalPoint_zero (X : ChartTower p K a FF ℓA) :
    X.T₂ true (evalPoint (restrictPoint K.val (chartSubring X.C₂)) 0) = restrictPoint (X.Θ.act K.val 0) (chartSubring X.C₁) := by
  have hact := (X.h₂ true).act K.val 0 (fun f => rfl) (fun l => by simp)
  have e0 : (fun l => K.val (X.ν₂ : K) * (0 : Fin X.e → Ω) l) = (0 : Fin X.e → Ω) := by funext; simp
  rw [e0] at hact
  simpa using hact

theorem exists_hasSum_secondExtension_evalPoint [CompleteSpace Ω] (hL : HenselianFunctionValuesMemHenselization k Ω) (X : ChartTower p K a FF ℓA) (c : Fin X.e → Polynomial k)
    (hc : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (b : chartSubring X.C₁) :
    ∃ γ : (Fin 2 →₀ ℕ) → Ω, (∀ d, γ d ∈ closure (K : Set Ω)) ∧ Tendsto γ cofinite (𝓝 0) ∧
      ∀ t ω : Ω, ‖t‖ ≤ 1 → ‖ω‖ ≤ 1 →
        HasSum (fun d => γ d * ∏ i, ![t, ω] i ^ d i)
          (X.T₂ true (evalPoint (restrictPoint K.val (chartSubring X.C₂)) fun i => Polynomial.aeval ω (c i) * t) b) := by
  have hf := (X.h₂ true).hf b (liftToSecondChart X b) rfl
  have hg := isHenselianFunctionWithResidue_comp (surfaceSubstitution X.C₂ c hc) (map_extendedMaximalIdeal_surfaceSubstitution_le X.C₂ c hc) hf
  rw [extendedMaximalIdeal_eq_map_C] at hg
  obtain ⟨cc, hc1, hc2⟩ := henselianIsRestrictedPowerSeries (chartSubring X.C₂) (valuationLtOneIdeal X.C₂) Ω 2 _ _ hg
  obtain ⟨-, ht, hs⟩ := hc2 _ (isAdmissiblePoint_restrictPoint X.C₂)
  refine ⟨fun d => cc (restrictPoint K.val (chartSubring X.C₂)) d, fun d => ?_, ht, fun t ω ht1 hω1 => ?_⟩
  · have := (hL K X.C₂ (chartSubring X.C₂) (valuationLtOneIdeal X.C₂) (fun π => cc π d) _ (restrictPoint K.val (chartSubring X.C₂))
      (hc1 _) (fun z => mem_localHenselization_of_mem_ring X.C₂ (coe_chartSubring_mem_ring X.C₂ z)) (fun z hz => norm_lt_one_of_mem_valuationLtOneIdeal X.C₂ z hz)).1
    exact localHenselization_subset_closure X.C₂ this
  · have h := hs ![t, ω] (fun i => by fin_cases i <;> simpa)
    have e2 : eval₂Hom (restrictPoint K.val (chartSubring X.C₂)) ![t, ω] = evalPoint (restrictPoint K.val (chartSubring X.C₂)) ![t, ω] := rfl
    rw [e2, evalPoint_comp_surfaceSubstitution] at h
    exact h

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution
