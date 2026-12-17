import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalHenselizationMembership
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1}

noncomputable def valuationLtOneIdeal (C : ValuationChart (normValuation Ω) K) : Ideal (chartSubring C) := Ideal.span {r | restrictValuation (normValuation Ω) K (r : K) < 1}

theorem extendedMaximalIdeal_eq_map_C (C : ValuationChart (normValuation Ω) K) (e : ℕ) :
    extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring C) e = (valuationLtOneIdeal C).map (MvPolynomial.C : chartSubring C →+* MvPolynomial (Fin e) (chartSubring C)) := by
  rw [valuationLtOneIdeal, Ideal.map_span, extendedMaximalIdeal]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, rfl⟩

theorem coe_chartSubring_mem_ring (C : ValuationChart (normValuation Ω) K) (z : chartSubring C) : ((z : K) : Ω) ∈ C.R := z.2

theorem norm_lt_one_of_mem_valuationLtOneIdeal (C : ValuationChart (normValuation Ω) K) : ∀ z ∈ valuationLtOneIdeal C, ‖((z : K) : Ω)‖ < 1 := by
  intro z hz
  unfold valuationLtOneIdeal at hz
  refine Submodule.span_induction (p := fun (z : chartSubring C) _ => ‖((z : K) : Ω)‖ < 1) ?_ ?_ ?_ ?_ hz
  · intro x hx
    have h : ‖((x : K) : Ω)‖₊ < 1 := hx
    exact_mod_cast h
  · simp
  · intro x y _ _ hx hy
    have e : (((x + y : chartSubring C) : K) : Ω) = ((x : K) : Ω) + ((y : K) : Ω) := rfl
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  · intro c x _ hx
    have e : (((c • x : chartSubring C) : K) : Ω) = ((c : K) : Ω) * ((x : K) : Ω) := rfl
    rw [e, norm_mul]
    calc ‖((c : K) : Ω)‖ * ‖((x : K) : Ω)‖ ≤ 1 * ‖((x : K) : Ω)‖ :=
          mul_le_mul_of_nonneg_right (norm_le_one_of_mem_ring C (coe_chartSubring_mem_ring C c)) (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

theorem restrictPoint_apply (C : ValuationChart (normValuation Ω) K) (z : chartSubring C) : restrictPoint K.val (chartSubring C) z = ((z : K) : Ω) := rfl

theorem isAdmissiblePoint_restrictPoint (C : ValuationChart (normValuation Ω) K) : IsAdmissiblePoint (valuationLtOneIdeal C) (restrictPoint K.val (chartSubring C)) :=
  ⟨fun z => norm_le_one_of_mem_ring C (coe_chartSubring_mem_ring C z), fun z hz => norm_lt_one_of_mem_valuationLtOneIdeal C z hz⟩

theorem norm_evalPoint_le_one (C : ValuationChart (normValuation Ω) K) {e : ℕ} {σ : Fin e → Ω} (hσ : ∀ i, ‖σ i‖ ≤ 1)
    (q : MvPolynomial (Fin e) (chartSubring C)) : ‖evalPoint (restrictPoint K.val (chartSubring C)) σ q‖ ≤ 1 := by
  induction q using MvPolynomial.induction_on with
  | C z => simpa [evalPoint, restrictPoint_apply] using norm_le_one_of_mem_ring C (coe_chartSubring_mem_ring C z)
  | add q r hq hr =>
    rw [RingHom.map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hq hr)
  | mul_X q i hq =>
    rw [map_mul, norm_mul]
    have h : ‖evalPoint (restrictPoint K.val (chartSubring C)) σ (X i)‖ ≤ 1 := by simpa [evalPoint] using hσ i
    calc _ ≤ 1 * 1 := mul_le_mul hq h (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem isAdmissiblePoint_evalPoint_of_norm_le_one (C : ValuationChart (normValuation Ω) K) {e : ℕ} {σ : Fin e → Ω} (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    IsAdmissiblePoint (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring C) e) (evalPoint (restrictPoint K.val (chartSubring C)) σ) := by
  refine ⟨norm_evalPoint_le_one C hσ, fun q hq => ?_⟩
  unfold extendedMaximalIdeal at hq
  refine Submodule.span_induction (p := fun q _ => ‖evalPoint (restrictPoint K.val (chartSubring C)) σ q‖ < 1) ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨r, hr, rfl⟩
    have h : ‖((r : K) : Ω)‖₊ < 1 := hr
    simpa [evalPoint, restrictPoint_apply] using (show ‖((r : K) : Ω)‖ < 1 by exact_mod_cast h)
  · simp
  · intro x y _ _ hx hy
    rw [RingHom.map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  · intro c x _ hx
    rw [smul_eq_mul, map_mul, norm_mul]
    calc _ ≤ 1 * ‖evalPoint (restrictPoint K.val (chartSubring C)) σ x‖ :=
          mul_le_mul_of_nonneg_right (norm_evalPoint_le_one C hσ c) (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

theorem thirdChart_ring_le_fourthChart_ring (X : ChartTower p K a FF ℓA) : X.C₃.R ≤ X.C₄.R := X.h₄.le.1.1

def castToRefinedChartRing (X : ChartTower p K a FF ℓA) (b : chartSubring X.C₃) : chartSubring X.C₄ := ⟨(b : K), thirdChart_ring_le_fourthChart_ring X (coe_chartSubring_mem_ring X.C₃ b)⟩

theorem exists_hasSum_fourthExtension_evalPoint [CompleteSpace Ω] (hT : HenselianIsRestrictedPowerSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (X : ChartTower p K a FF ℓA) (b : chartSubring X.C₃) :
    ∃ c : (Fin X.e →₀ ℕ) → Ω, (∀ d, ‖c d‖ ≤ 1) ∧ Tendsto c cofinite (𝓝 0) ∧
      (∀ d, c d ∈ closure (K : Set Ω)) ∧ ∀ σ : Fin X.e → Ω, (∀ i, ‖σ i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, σ i ^ d i) (X.T₄ (evalPoint (restrictPoint K.val (chartSubring X.C₄)) σ) b) := by
  have hf := X.h₄.hf b (castToRefinedChartRing X b) rfl
  rw [extendedMaximalIdeal_eq_map_C] at hf
  obtain ⟨c, hc1, hc2⟩ := hT (chartSubring X.C₄) (valuationLtOneIdeal X.C₄) Ω X.e (fun π => X.T₄ π b) (MvPolynomial.C (castToRefinedChartRing X b)) hf
  obtain ⟨hn, ht, hs⟩ := hc2 _ (isAdmissiblePoint_restrictPoint X.C₄)
  refine ⟨c (restrictPoint K.val (chartSubring X.C₄)), hn, ht, fun d => ?_, fun σ hσ => hs σ hσ⟩
  have h := (hL K X.C₄ (chartSubring X.C₄) (valuationLtOneIdeal X.C₄) (fun π => c π d) _ (restrictPoint K.val (chartSubring X.C₄)) (hc1 d)
    (fun z => mem_localHenselization_of_mem_ring X.C₄ (coe_chartSubring_mem_ring X.C₄ z)) (fun z hz => norm_lt_one_of_mem_valuationLtOneIdeal X.C₄ z hz)).1
  exact localHenselization_subset_closure X.C₄ h

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
