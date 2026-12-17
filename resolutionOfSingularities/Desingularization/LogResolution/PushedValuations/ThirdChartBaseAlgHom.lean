import Desingularization.LogResolution.StableChartRefinement.PushedToricRefinement
import Desingularization.LogResolution.PushedValuations.TorusStableChart
import Desingularization.LogResolution.StableChartRefinement.PushedParameterNorms
import Desingularization.LogResolution.StableChartRefinement.LogNormalizer
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace GaussGroundField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem norm_embedding_sub_lt_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (b : centerSubring X.C₃) (f : adjoinTuple K ![Y.u])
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

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have e : y = x + (y - x) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)]
  exact max_eq_left h.le

noncomputable def baseAlgHom (Y : PushedValuationWithFamilies X) : K →ₐ[k] Ω := Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))

theorem baseAlgHom_apply (Y : PushedValuationWithFamilies X) (z : K) : baseAlgHom Y z = Y.Q (inclusion le_sup_left z) := rfl

theorem baseAlgHom_mem_fieldRange (Y : PushedValuationWithFamilies X) (z : K) : baseAlgHom Y z ∈ Y.Q.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩

theorem mem_of_mem_centerRing_thirdChart {z : Ω} (hz : z ∈ X.C₃.R) : z ∈ K := MonomialElements.mem_of_mem_centerRing X.C₃ hz

theorem norm_le_one_of_mem_centerRing {C : ValuationChart (normValuation Ω) K} {z : Ω} (hz : z ∈ C.R) : ‖z‖ ≤ 1 := by
  have := MonomialElements.nnnorm_le_one_of_mem_centerRing C hz; exact_mod_cast this

theorem norm_baseAlgHom_sub_lt_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) : ‖baseAlgHom Y z - z‖ < 1 :=
  norm_embedding_sub_lt_one Y ⟨z, hz⟩ _ rfl

theorem norm_baseAlgHom_le_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) : ‖baseAlgHom Y z‖ ≤ 1 := by
  have h1 : ‖baseAlgHom Y z‖ ≤ max ‖baseAlgHom Y z - z‖ ‖(z : Ω)‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (baseAlgHom Y z - z) (z : Ω)
  exact h1.trans (max_le (norm_baseAlgHom_sub_lt_one Y z hz).le (norm_le_one_of_mem_centerRing hz))

theorem norm_baseAlgHom_lt_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) (h : ‖(z : Ω)‖ < 1) :
    ‖baseAlgHom Y z‖ < 1 := by
  have h1 : ‖baseAlgHom Y z‖ ≤ max ‖baseAlgHom Y z - z‖ ‖(z : Ω)‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (baseAlgHom Y z - z) (z : Ω)
  exact h1.trans_lt (max_lt (norm_baseAlgHom_sub_lt_one Y z hz) h)

theorem norm_baseAlgHom_eq_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) (h : ‖(z : Ω)‖ = 1) :
    ‖baseAlgHom Y z‖ = 1 := by
  have := norm_baseAlgHom_sub_lt_one Y z hz
  rw [← h]; exact norm_eq_of_norm_sub_lt (by rw [h]; exact this)

theorem norm_baseAlgHom_eq_of_isMonomial [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) (hm : X.C₃.IsMonomial (z : Ω)) :
    ‖baseAlgHom Y z‖ = ‖(z : Ω)‖ :=
  MonomialElements.norm_embedding_eq_of_isMonomial Y ⟨z, hz⟩ hm _ rfl

theorem baseAlgHom_ne_zero (Y : PushedValuationWithFamilies X) (z : K) (h : (z : Ω) ≠ 0) : baseAlgHom Y z ≠ 0 := by
  intro h0
  have : z = 0 := (map_eq_zero_iff (baseAlgHom Y) (baseAlgHom Y).toRingHom.injective).1 h0
  exact h (by rw [this]; rfl)

section
variable {L' : IntermediateField k Ω} (R : ValuationChart (normValuation Ω) L')

theorem monomialCoords_thirdChart_mem (l : Fin X.C₃.r) : X.C₃.x l ∈ K := mem_of_mem_centerRing_thirdChart (X.C₃.x_mem l).1
theorem paramCoords_thirdChart_mem (l : Fin X.C₃.c) : X.C₃.y l ∈ K := mem_of_mem_centerRing_thirdChart (X.C₃.y_mem l).1

theorem isMultipleOfFullMonomial_baseAlgHom_of_norm_lt_one (Y : PushedValuationWithFamilies X) (hR : ∀ z : K, (z : Ω) ∈ X.C₃.R → baseAlgHom Y z ∈ R.R)
    (hx : ∀ l, R.IsMultipleOfFullMonomial (baseAlgHom Y ⟨X.C₃.x l, monomialCoords_thirdChart_mem l⟩)) (hy : ∀ l, R.IsMultipleOfFullMonomial (baseAlgHom Y ⟨X.C₃.y l, paramCoords_thirdChart_mem l⟩)) :
    ∀ z : K, (z : Ω) ∈ X.C₃.R → ‖(z : Ω)‖ < 1 → R.IsMultipleOfFullMonomial (baseAlgHom Y z) := by
  intro z hz hz1
  have hw : normValuation Ω (z : Ω) < 1 := by
    show ‖(z : Ω)‖₊ < 1
    exact_mod_cast hz1
  obtain ⟨α, β, hα, hβ, he⟩ := X.C₃.max_eq z hz hw
  have hze : z = ∑ i, (⟨α i, mem_of_mem_centerRing_thirdChart (hα i)⟩ : K) * ⟨X.C₃.x i, monomialCoords_thirdChart_mem i⟩ +
      ∑ j, (⟨β j, mem_of_mem_centerRing_thirdChart (hβ j)⟩ : K) * ⟨X.C₃.y j, paramCoords_thirdChart_mem j⟩ := Subtype.ext (by simp [he])
  unfold ValuationChart.IsMultipleOfFullMonomial at hx hy ⊢
  rw [hze, map_add, map_sum, map_sum, add_div, Finset.sum_div, Finset.sum_div]
  refine R.R.add_mem (R.R.sum_mem fun i _ => ?_) (R.R.sum_mem fun j _ => ?_)
  · rw [map_mul, mul_div_assoc]; exact R.R.mul_mem (hR _ (hα i)) (hx i)
  · rw [map_mul, mul_div_assoc]; exact R.R.mul_mem (hR _ (hβ j)) (hy j)

theorem isMonomial_baseAlgHom [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (hR : ∀ z : K, (z : Ω) ∈ X.C₃.R → baseAlgHom Y z ∈ R.R)
    (hxm : ∀ l, R.IsMonomial (baseAlgHom Y ⟨X.C₃.x l, monomialCoords_thirdChart_mem l⟩)) :
    ∀ z : K, X.C₃.IsMonomial (z : Ω) → R.IsMonomial (baseAlgHom Y z) := by
  intro z hm
  obtain ⟨e, he, he1, m, hzm⟩ := hm
  have heK := mem_of_mem_centerRing_thirdChart he
  have hze : z = (⟨e, heK⟩ : K) * ∏ i, (⟨X.C₃.x i, monomialCoords_thirdChart_mem i⟩ : K) ^ m i := Subtype.ext (by
    rw [hzm, MulMemClass.coe_mul, IntermediateField.coe_prod]; congr 1)
  rw [hze, map_mul, map_prod]
  have h1 : ‖e‖ = 1 := by have := congrArg (fun x : ℝ≥0 => (x : ℝ)) he1; simpa using this
  refine MonomialElements.isMonomial_mul R (MonomialElements.isMonomial_of_nnnorm_eq_one R (hR _ he) (Subtype.ext (norm_baseAlgHom_eq_one Y ⟨e, heK⟩ he h1)))
    (MonomialElements.isMonomial_prod R _ _ fun i _ => ?_)
  rw [map_zpow₀]; exact MonomialElements.isMonomial_zpow R (hxm i) _

end

end GaussGroundField
end Desingularization.LogResolution.PushedBall.PushedRefinement
