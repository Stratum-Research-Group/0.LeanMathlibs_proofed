import Desingularization.LogResolution.StableChartRefinement.CenterRingHenselization
import Desingularization.LogResolution.StableChartRefinement.MultiplicativelyIndependentValues
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.ValuationCharts.NewtonPolynomial
import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

def maximalIdeal (C : ValuationChart (normValuation Ω) K) : Ideal (centerSubring C) := Ideal.span {r | restrict (normValuation Ω) K (r : K) < 1}

theorem maximalIdealMvPolynomial_eq_map (C : ValuationChart (normValuation Ω) K) (e : ℕ) :
    Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C) e = (maximalIdeal C).map (MvPolynomial.C : centerSubring C →+* MvPolynomial (Fin e) (centerSubring C)) := by
  rw [maximalIdeal, Ideal.map_span, Desingularization.HenselianFunctions.maximalIdealMvPolynomial]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩

theorem coe_centerSubring_mem_centerRing (C : ValuationChart (normValuation Ω) K) (z : centerSubring C) : ((z : K) : Ω) ∈ C.R := z.2

theorem norm_lt_one_of_mem_maximalIdeal (C : ValuationChart (normValuation Ω) K) : ∀ z ∈ maximalIdeal C, ‖((z : K) : Ω)‖ < 1 := by
  intro z hz
  unfold maximalIdeal at hz
  refine Submodule.span_induction (p := fun (z : centerSubring C) _ => ‖((z : K) : Ω)‖ < 1) ?_ ?_ ?_ ?_ hz
  · intro x hx
    have : ‖((x : K) : Ω)‖₊ < 1 := hx
    exact_mod_cast this
  · simp
  · intro x y _ _ hx hy
    have e : (((x + y : centerSubring C) : K) : Ω) = ((x : K) : Ω) + ((y : K) : Ω) := rfl
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  · intro c x _ hx
    have e : (((c • x : centerSubring C) : K) : Ω) = ((c : K) : Ω) * ((x : K) : Ω) := rfl
    rw [e, norm_mul]
    calc ‖((c : K) : Ω)‖ * ‖((x : K) : Ω)‖ ≤ 1 * ‖((x : K) : Ω)‖ :=
          mul_le_mul_of_nonneg_right (norm_le_one_of_mem_centerRing C (coe_centerSubring_mem_centerRing C c)) (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

theorem restrictPoint_apply (C : ValuationChart (normValuation Ω) K) (z : centerSubring C) : restrictPoint K.val (centerSubring C) z = ((z : K) : Ω) := rfl

theorem isAdmissible_restrictPoint (C : ValuationChart (normValuation Ω) K) : Desingularization.HenselianFunctions.IsAdmissible (maximalIdeal C) (restrictPoint K.val (centerSubring C)) :=
  ⟨fun z => norm_le_one_of_mem_centerRing C (coe_centerSubring_mem_centerRing C z), fun z hz => norm_lt_one_of_mem_maximalIdeal C z hz⟩

theorem norm_evalPoint_le_one (C : ValuationChart (normValuation Ω) K) {e : ℕ} {σ : Fin e → Ω} (hσ : ∀ i, ‖σ i‖ ≤ 1)
    (q : MvPolynomial (Fin e) (centerSubring C)) : ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring C)) σ q‖ ≤ 1 := by
  induction q using MvPolynomial.induction_on with
  | C z => simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply] using norm_le_one_of_mem_centerRing C (coe_centerSubring_mem_centerRing C z)
  | add q r hq hr => rw [RingHom.map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hq hr)
  | mul_X q i hq =>
    rw [map_mul, norm_mul]
    have : ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring C)) σ (X i)‖ ≤ 1 := by simpa [Desingularization.HenselianFunctions.evalPoint] using hσ i
    calc _ ≤ 1 * 1 := mul_le_mul hq this (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem isAdmissible_evalPoint (C : ValuationChart (normValuation Ω) K) {e : ℕ} {σ : Fin e → Ω} (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C) e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring C)) σ) := by
  refine ⟨norm_evalPoint_le_one C hσ, fun q hq => ?_⟩
  unfold Desingularization.HenselianFunctions.maximalIdealMvPolynomial at hq
  refine Submodule.span_induction (p := fun q _ => ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring C)) σ q‖ < 1) ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨r, hr, rfl⟩
    have : ‖((r : K) : Ω)‖₊ < 1 := hr
    simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply] using (show ‖((r : K) : Ω)‖ < 1 by exact_mod_cast this)
  · simp
  · intro x y _ _ hx hy
    rw [RingHom.map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  · intro c x _ hx
    rw [smul_eq_mul, map_mul, norm_mul]
    calc _ ≤ 1 * ‖Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring C)) σ x‖ :=
          mul_le_mul_of_nonneg_right (norm_evalPoint_le_one C hσ c) (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

theorem thirdChart_le_fourthChart (X : ChartTower p K a FF ℓA) : X.C₃.R ≤ X.C₄.R := X.h₄.le.1.1

def liftToFinerChart (X : ChartTower p K a FF ℓA) (b : centerSubring X.C₃) : centerSubring X.C₄ := ⟨(b : K), thirdChart_le_fourthChart X (coe_centerSubring_mem_centerRing X.C₃ b)⟩

theorem exists_surjective_groundIn_norm_sub_restrictPoint_le (C : ValuationChart (normValuation Ω) K) (hC : C.IsCenterOfFiniteType κg) {γ : Subfield K} (hγ : γ = groundComapSubfield κg K) :
    IsGround (groundIn γ (centerSubring C)) → ∃ ι : groundIn γ (centerSubring C) →+* κg, Function.Surjective ι ∧ ∃ ρ : ℝ, ρ < 1 ∧
      ∀ c : groundIn γ (centerSubring C), ‖restrictPoint K.val (centerSubring C) c - (ι c : Ω)‖ ≤ ρ := by
  subst hγ
  intro _
  refine ⟨((restrictPoint K.val (centerSubring C)).comp (groundIn (groundComapSubfield κg K) (centerSubring C)).subtype).codRestrict κg fun c => c.2, fun c => ?_, 0, one_pos,
    fun c => le_of_eq (norm_eq_zero.2 (sub_self _))⟩
  exact ⟨⟨⟨⟨c, mem_of_mem_centerRing C (mem_centerRing_of_isCenterOfFiniteType hC c c.2)⟩, mem_centerRing_of_isCenterOfFiniteType hC c c.2⟩, c.2⟩, rfl⟩

theorem exists_hasSum_fourthPointMap_expansion [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hT : PresentedFunctionTateExpansion.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (X : ChartTower p K a FF ℓA) (b : centerSubring X.C₃) :
    ∃ c : (Fin X.e →₀ ℕ) → Ω, (∀ d, ‖c d‖ ≤ 1) ∧ Tendsto c cofinite (𝓝 0) ∧
      (∀ d, c d ∈ closure (K : Set Ω)) ∧ ∀ σ : Fin X.e → Ω, (∀ i, ‖σ i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, σ i ^ d i) (X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ) b) := by
  have hf := X.h₄.hf b (liftToFinerChart X b) rfl
  rw [maximalIdealMvPolynomial_eq_map] at hf
  obtain ⟨c, hc1, hc2⟩ := hT (centerSubring X.C₄) (groundIn X.Θ.gr (centerSubring X.C₄)) (maximalIdeal X.C₄) Ω X.e (fun π => X.T₄ π b) (MvPolynomial.C (liftToFinerChart X b)) hf
  obtain ⟨hn, ht, hs⟩ := hc2 _ (isAdmissible_restrictPoint X.C₄)
  refine ⟨c (restrictPoint K.val (centerSubring X.C₄)), hn, ht, fun d => ?_, fun σ hσ => hs σ hσ⟩
  have := (hL κg K X.C₄ X.fourthChart_isCenterOfFiniteType (centerSubring X.C₄) _ (maximalIdeal X.C₄) (fun π => c π d) _ (restrictPoint K.val (centerSubring X.C₄)) (hc1 d)
    (fun z => mem_localHenselization_of_mem_centerRing X.C₄ X.fourthChart_isCenterOfFiniteType (coe_centerSubring_mem_centerRing X.C₄ z)) (fun z hz => norm_lt_one_of_mem_maximalIdeal X.C₄ z hz)
    (exists_surjective_groundIn_norm_sub_restrictPoint_le X.C₄ X.fourthChart_isCenterOfFiniteType X.grΘ.1)).1
  exact localHenselization_subset_closure X.C₄ this

end PushedPoint
end Desingularization.LogResolution.PushedBall
