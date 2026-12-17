import Desingularization.LogResolution.PushedValuations.PushedParameterConditions
import Desingularization.LogResolution.StableChartRefinement.FlowExtension
import Desingularization.LogResolution.StableChartRefinement.PushedParameterNorms
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraExtension
import Desingularization.LogResolution.StableChartRefinement.LogNormalizer
import Desingularization.LogResolution.StableChartRefinement.InvariantRadius
import Desingularization.LogResolution.StableChartRefinement.CenterLocalizationAlgHom
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace AlmostInvariance
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have h1 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  have h2 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa using IsUltrametricDist.norm_add_le_max (x - y) y
  rw [norm_sub_rev] at h2
  rcases le_total ‖y - x‖ ‖x‖ with h3 | h3
  · rw [max_eq_right h3] at h1
    rcases le_total ‖y - x‖ ‖y‖ with h4 | h4
    · rw [max_eq_right h4] at h2; exact le_antisymm h1 h2
    · rw [max_eq_left h4] at h2; exact absurd (h2.trans_lt h) (lt_irrefl _)
  · exact absurd (h3.trans_lt h) (lt_irrefl _)

theorem norm_le_one_of_norm_sub_lt_one {x y : Ω} (h : ‖y - x‖ < 1) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  have h1 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  exact h1.trans (max_le h.le hx)

theorem norm_embedding_sub_lt_one_of_mem_thirdChart [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (b : centerSubring X.C₃) (f : adjoinTuple K ![Y.u])
    (hf : (f : Ω) = ((b : K) : Ω)) : ‖Y.Q f - ((b : K) : Ω)‖ < 1 := by
  have hb4 : ((b : K) : Ω) ∈ X.C₄.R := X.h₄.le.1.1 b.2
  set σ : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) with hσ
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ) := by
    refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) _ (fun r => ⟨?_, fun hr => ?_⟩) σ (MonomialElements.norm_fourthScale_mul_scaledParams_div_le_one Y)
    · have h0 := MonomialElements.nnnorm_le_one_of_mem_centerRing X.C₄ r.2
      show ‖((r : K) : Ω)‖ ≤ 1
      exact_mod_cast h0
    · exact hr
  rw [Y.Q_eq b f hf]
  have h1 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one (X.h₄.hf b ⟨b, hb4⟩ rfl) _ hadm).1
  simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint] using h1

def IsAlmostInvariantInUnitBall (Y : PushedValuationWithFamilies X) (x : Ω) : Prop := ∃ f : adjoinTuple K ![Y.u], (f : Ω) = x ∧ ‖x‖ ≤ 1 ∧ ‖Y.Q f - x‖ < 1

theorem isAlmostInvariantInUnitBall_add (Y : PushedValuationWithFamilies X) {x y : Ω} (hx : IsAlmostInvariantInUnitBall Y x) (hy : IsAlmostInvariantInUnitBall Y y) : IsAlmostInvariantInUnitBall Y (x + y) := by
  obtain ⟨f, rfl, hf1, hfq⟩ := hx
  obtain ⟨g, rfl, hg1, hgq⟩ := hy
  refine ⟨f + g, by simp, ?_, ?_⟩
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hf1 hg1)
  · rw [map_add, show Y.Q f + Y.Q g - ((f : Ω) + g) = (Y.Q f - f) + (Y.Q g - g) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hfq hgq)

theorem isAlmostInvariantInUnitBall_mul (Y : PushedValuationWithFamilies X) {x y : Ω} (hx : IsAlmostInvariantInUnitBall Y x) (hy : IsAlmostInvariantInUnitBall Y y) : IsAlmostInvariantInUnitBall Y (x * y) := by
  obtain ⟨f, rfl, hf1, hfq⟩ := hx
  obtain ⟨g, rfl, hg1, hgq⟩ := hy
  have hQg : ‖Y.Q g‖ ≤ 1 := norm_le_one_of_norm_sub_lt_one hgq hg1
  refine ⟨f * g, by simp, ?_, ?_⟩
  · rw [norm_mul]; exact mul_le_one₀ hf1 (norm_nonneg _) hg1
  · rw [map_mul, show Y.Q f * Y.Q g - ((f : Ω) * g) = (Y.Q f - f) * Y.Q g + (f : Ω) * (Y.Q g - g) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hfq hQg
    · rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hf1 (norm_nonneg _) hgq

theorem isAlmostInvariantInUnitBall_algebraMap (Y : PushedValuationWithFamilies X) (c : k) : IsAlmostInvariantInUnitBall Y (algebraMap k Ω c) := by
  refine ⟨algebraMap k (adjoinTuple K ![Y.u]) c, rfl, ?_, ?_⟩
  · have h0 := MonomialElements.nnnorm_le_one_of_mem_centerRing X.C₁ (X.C₁.R.algebraMap_mem c)
    exact_mod_cast h0
  · rw [AlgHom.commutes, sub_self, norm_zero]; exact one_pos

theorem gaussVariable_mem_adjoinTuple (Y : PushedValuationWithFamilies X) : Y.u ∈ adjoinTuple K ![Y.u] :=
  (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)

theorem isAlmostInvariantInUnitBall_gaussVariable (Y : PushedValuationWithFamilies X) : IsAlmostInvariantInUnitBall Y Y.u := by
  refine ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Y⟩, rfl, ?_, ?_⟩
  · have h := (MonomialElements.nnnorm_gaussVariable_and_scaledParams Y).1
    have h2 : ‖Y.u‖₊ ≤ 1 := h ▸ Y.ru_lt.le
    exact_mod_cast h2
  · rw [Y.Q_u _ rfl, sub_self, norm_zero]; exact one_pos

theorem isAlmostInvariantInUnitBall_of_mem_thirdChart [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) {x : Ω} (hx : x ∈ X.C₃.R) : IsAlmostInvariantInUnitBall Y x := by
  have hK : x ∈ K := MonomialElements.mem_of_mem_centerRing X.C₃ hx
  refine ⟨⟨x, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩, rfl, ?_, ?_⟩
  · have h0 := MonomialElements.nnnorm_le_one_of_mem_centerRing X.C₃ hx
    exact_mod_cast h0
  · exact norm_embedding_sub_lt_one_of_mem_thirdChart Y ⟨⟨x, hK⟩, hx⟩ _ rfl

theorem isAlmostInvariantInUnitBall_div (Y : PushedValuationWithFamilies X) {x y : Ω} (hx : IsAlmostInvariantInUnitBall Y x) (hy : IsAlmostInvariantInUnitBall Y y) (hy1 : ‖y‖ = 1) : IsAlmostInvariantInUnitBall Y (x / y) := by
  obtain ⟨f, rfl, hf1, hfq⟩ := hx
  obtain ⟨g, rfl, -, hgq⟩ := hy
  have hg0 : (g : Ω) ≠ 0 := by intro h; rw [h, norm_zero] at hy1; exact zero_ne_one hy1
  have hQg : ‖Y.Q g‖ = 1 := by rw [← hy1]; exact norm_eq_of_norm_sub_lt (by rw [hy1]; exact hgq)
  have hQg0 : Y.Q g ≠ 0 := by intro h; rw [h, norm_zero] at hQg; exact zero_ne_one hQg
  refine ⟨f / g, by simp, ?_, ?_⟩
  · rw [norm_div, hy1, div_one]; exact hf1
  · rw [map_div₀, div_sub_div _ _ hQg0 hg0, norm_div, norm_mul, hQg, hy1, mul_one, div_one,
      show Y.Q f * (g : Ω) - Y.Q g * f = (Y.Q f - f) * g - (f : Ω) * (Y.Q g - g) by ring]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hy1, mul_one]; exact hfq
    · rw [norm_neg, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hf1 (norm_nonneg _) hgq

def almostInvariantSubalgebra (Y : PushedValuationWithFamilies X) : Subalgebra k Ω where
  carrier := {x | IsAlmostInvariantInUnitBall Y x}
  mul_mem' := fun hx hy => isAlmostInvariantInUnitBall_mul Y hx hy
  add_mem' := fun hx hy => isAlmostInvariantInUnitBall_add Y hx hy
  algebraMap_mem' := isAlmostInvariantInUnitBall_algebraMap Y

theorem isAlmostInvariantInUnitBall_of_mem_centerLocalization [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (A : FormalFlow K) (hSg : (A.Sg : Set Ω) ⊆ X.C₁.R) {x : Ω}
    (hx : x ∈ centerLocalization (normValuation Ω) (A.Sg ⊔ Algebra.adjoin k (Set.range ![Y.u]))) : IsAlmostInvariantInUnitBall Y x := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  have hle : A.Sg ⊔ Algebra.adjoin k (Set.range ![Y.u]) ≤ almostInvariantSubalgebra Y := by
    refine sup_le (fun z hz => isAlmostInvariantInUnitBall_of_mem_thirdChart Y (MonomialElements.firstChart_centerRing_le_thirdChart X (hSg hz))) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exact isAlmostInvariantInUnitBall_gaussVariable Y
  have h1' : ‖h‖₊ = 1 := h1
  exact isAlmostInvariantInUnitBall_div Y (hle hg) (hle hh) (by rw [← coe_nnnorm, h1', NNReal.coe_one])

theorem norm_embedding_eq_of_isMonomial_secondChart [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (f : adjoinTuple K ![Y.u]) (hf : X.C₂.IsMonomial (f : Ω)) :
    ‖Y.Q f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, he, he1, c, hfe⟩ := hf
  have he3 : e ∈ X.C₃.R := (X.h₃ true).le.1.1 he
  have heK : e ∈ K := MonomialElements.mem_of_mem_centerRing X.C₂ he
  have hxK : ∀ i, X.C₂.x i ∈ K := fun i => MonomialElements.mem_of_mem_centerRing X.C₂ (X.C₂.x_mem i).1
  let E : adjoinTuple K ![Y.u] := ⟨e, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) heK⟩
  let Xi : Fin X.C₂.r → adjoinTuple K ![Y.u] := fun i => ⟨X.C₂.x i, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (hxK i)⟩
  have hcoe : ((E * ∏ i, Xi i ^ c i : adjoinTuple K ![Y.u]) : Ω) = e * ∏ i, X.C₂.x i ^ c i := by
    have h := map_mul (adjoinTuple K ![Y.u]).val E (∏ i, Xi i ^ c i)
    rw [map_prod] at h
    simp only [map_zpow₀] at h
    exact h
  have hF : f = E * ∏ i, Xi i ^ c i := Subtype.ext (hfe.trans hcoe.symm)
  have he1' : ‖e‖ = 1 := by have : ‖e‖₊ = 1 := he1; rw [← coe_nnnorm, this, NNReal.coe_one]
  have hQE : ‖Y.Q E‖ = ‖e‖ :=
    norm_eq_of_norm_sub_lt (by rw [he1']; exact norm_embedding_sub_lt_one_of_mem_thirdChart Y ⟨⟨e, heK⟩, he3⟩ E rfl)
  have hQX : ∀ i, ‖Y.Q (Xi i)‖ = ‖X.C₂.x i‖ := fun i =>
    MonomialElements.norm_embedding_eq_of_isMonomial Y ⟨⟨X.C₂.x i, hxK i⟩, (X.h₃ true).le.1.1 (X.C₂.x_mem i).1⟩
      (MonomialElements.isMonomial_of_isDominatedBy (X.h₃ true).le (MonomialElements.isMonomial_monomialCoords X.C₂ i)) (Xi i) rfl
  have : ‖Y.Q f‖ = ‖e * ∏ i, X.C₂.x i ^ c i‖ := by
    rw [hF, map_mul, map_prod, norm_mul, norm_mul, norm_prod, norm_prod, hQE]
    simp_rw [map_zpow₀, norm_zpow, hQX]
  rw [this, ← hfe]

end AlmostInvariance
end Desingularization.LogResolution.PushedBall.PushedRefinement
