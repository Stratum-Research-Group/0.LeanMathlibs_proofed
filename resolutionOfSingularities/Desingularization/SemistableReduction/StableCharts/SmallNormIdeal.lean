import Desingularization.SemistableReduction.StableCharts.LocalHenselizationClosure
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1}

def smallNormIdeal (C : MonomialChart (normValuation Ω) K) : Ideal (chartSubring C) := Ideal.span {r | restrict (normValuation Ω) K (r : K) < 1}

theorem maximalIdealMvPolynomial_eq_map_smallNormIdeal (C : MonomialChart (normValuation Ω) K) (e : ℕ) :
    Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring C) e = (smallNormIdeal C).map (MvPolynomial.C : chartSubring C →+* MvPolynomial (Fin e) (chartSubring C)) := by
  rw [smallNormIdeal, Ideal.map_span, Desingularization.HenselianFunctions.maximalIdealMvPolynomial]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩

theorem coe_chartSubring_mem_localRing (C : MonomialChart (normValuation Ω) K) (z : chartSubring C) : ((z : K) : Ω) ∈ C.R := z.2

theorem norm_lt_one_of_mem_smallNormIdeal (C : MonomialChart (normValuation Ω) K) : ∀ z ∈ smallNormIdeal C, ‖((z : K) : Ω)‖ < 1 := by
  intro z hz
  unfold smallNormIdeal at hz
  refine Submodule.span_induction (p := fun (z : chartSubring C) _ => ‖((z : K) : Ω)‖ < 1) ?_ ?_ ?_ ?_ hz
  · intro x hx
    have : ‖((x : K) : Ω)‖₊ < 1 := hx
    exact_mod_cast this
  · simp
  · intro x y _ _ hx hy
    have e : (((x + y : chartSubring C) : K) : Ω) = ((x : K) : Ω) + ((y : K) : Ω) := rfl
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  · intro c x _ hx
    have e : (((c • x : chartSubring C) : K) : Ω) = ((c : K) : Ω) * ((x : K) : Ω) := rfl
    rw [e, norm_mul]
    calc ‖((c : K) : Ω)‖ * ‖((x : K) : Ω)‖ ≤ 1 * ‖((x : K) : Ω)‖ :=
          mul_le_mul_of_nonneg_right (norm_le_one_of_mem_localRing C (coe_chartSubring_mem_localRing C c)) (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

theorem restrictPoint_apply (C : MonomialChart (normValuation Ω) K) (z : chartSubring C) : restrictPoint K.val (chartSubring C) z = ((z : K) : Ω) := rfl

theorem isAdmissible_restrictPoint (C : MonomialChart (normValuation Ω) K) : Desingularization.HenselianFunctions.IsAdmissible (smallNormIdeal C) (restrictPoint K.val (chartSubring C)) :=
  ⟨fun z => norm_le_one_of_mem_localRing C (coe_chartSubring_mem_localRing C z), fun z hz => norm_lt_one_of_mem_smallNormIdeal C z hz⟩

theorem norm_evalPoint_le_one (C : MonomialChart (normValuation Ω) K) {e : ℕ} {σ : Fin e → Ω} (hσ : ∀ i, ‖σ i‖ ≤ 1)
    (q : MvPolynomial (Fin e) (chartSubring C)) : ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring C)) σ q‖ ≤ 1 := by
  induction q using MvPolynomial.induction_on with
  | C z => simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply] using norm_le_one_of_mem_localRing C (coe_chartSubring_mem_localRing C z)
  | add q r hq hr => rw [RingHom.map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hq hr)
  | mul_X q i hq =>
    rw [map_mul, norm_mul]
    have : ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring C)) σ (X i)‖ ≤ 1 := by simpa [Desingularization.HenselianFunctions.evalPoint] using hσ i
    calc _ ≤ 1 * 1 := mul_le_mul hq this (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem isAdmissible_evalPoint_restrictPoint (C : MonomialChart (normValuation Ω) K) {e : ℕ} {σ : Fin e → Ω} (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring C) e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring C)) σ) := by
  refine ⟨norm_evalPoint_le_one C hσ, fun q hq => ?_⟩
  unfold Desingularization.HenselianFunctions.maximalIdealMvPolynomial at hq
  refine Submodule.span_induction (p := fun q _ => ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring C)) σ q‖ < 1) ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨r, hr, rfl⟩
    have : ‖((r : K) : Ω)‖₊ < 1 := hr
    simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply] using (show ‖((r : K) : Ω)‖ < 1 by exact_mod_cast this)
  · simp
  · intro x y _ _ hx hy
    rw [RingHom.map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  · intro c x _ hx
    rw [smul_eq_mul, map_mul, norm_mul]
    calc _ ≤ 1 * ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring C)) σ x‖ :=
          mul_le_mul_of_nonneg_right (norm_evalPoint_le_one C hσ c) (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

theorem thirdChart_localRing_le_fourthChart (X : ChartTowerData p K a FF ℓA) : X.C₃.R ≤ X.C₄.R := X.h₄.le.1.1

def liftToRefinement (X : ChartTowerData p K a FF ℓA) (b : chartSubring X.C₃) : chartSubring X.C₄ := ⟨(b : K), thirdChart_localRing_le_fourthChart X (coe_chartSubring_mem_localRing X.C₃ b)⟩

theorem exists_hasSum_fourthExtensionMap_evalPoint [CompleteSpace Ω] (hT : HenselianFunctionsAreRestrictedPowerSeries.{u}) (hL : HenselianValuesMemHenselization k Ω) (X : ChartTowerData p K a FF ℓA) (b : chartSubring X.C₃) :
    ∃ c : (Fin X.e →₀ ℕ) → Ω, (∀ d, ‖c d‖ ≤ 1) ∧ Tendsto c cofinite (𝓝 0) ∧
      (∀ d, c d ∈ closure (K : Set Ω)) ∧ ∀ σ : Fin X.e → Ω, (∀ i, ‖σ i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, σ i ^ d i) (X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₄)) σ) b) := by
  have hf := X.h₄.hf b (liftToRefinement X b) rfl
  rw [maximalIdealMvPolynomial_eq_map_smallNormIdeal] at hf
  obtain ⟨c, hc1, hc2⟩ := hT (chartSubring X.C₄) (smallNormIdeal X.C₄) Ω X.e (fun π => X.T₄ π b) (MvPolynomial.C (liftToRefinement X b)) hf
  obtain ⟨hn, ht, hs⟩ := hc2 _ (isAdmissible_restrictPoint X.C₄)
  refine ⟨c (restrictPoint K.val (chartSubring X.C₄)), hn, ht, fun d => ?_, fun σ hσ => hs σ hσ⟩
  have := (hL K X.C₄ (chartSubring X.C₄) (smallNormIdeal X.C₄) (fun π => c π d) _ (restrictPoint K.val (chartSubring X.C₄)) (hc1 d)
    (fun z => mem_localHenselization_of_mem_localRing X.C₄ (coe_chartSubring_mem_localRing X.C₄ z)) (fun z hz => norm_lt_one_of_mem_smallNormIdeal X.C₄ z hz)).1
  exact localHenselization_subset_closure X.C₄ this

end PushedEmbedding
end Desingularization.SemistableReduction.FormalFlows
