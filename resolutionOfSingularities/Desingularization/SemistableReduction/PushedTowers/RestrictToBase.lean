import Desingularization.SemistableReduction.StableCharts.PushedInductionData
import Desingularization.SemistableReduction.PushedTowers.TorusStableLaterVariables
import Desingularization.SemistableReduction.StableCharts.PushedVariableNorms
import Desingularization.SemistableReduction.StableCharts.LogNormalizer
import Desingularization.SemistableReduction.StableCharts.GaussTupleEvaluation
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
namespace LaterGaussExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem norm_embedding_sub_lt_one [CompleteSpace Ω] (Y : PushedValuation X) (b : chartSubring X.C₃) (f : adjoinTuple K ![Y.u])
    (hf : (f : Ω) = ((b : K) : Ω)) : ‖Y.Q f - ((b : K) : Ω)‖ < 1 := by
  have hb4 : ((b : K) : Ω) ∈ X.C₄.R := X.h₄.le.1.1 b.2
  set σ : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) with hσ
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₄) X.e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₄)) σ) := by
    refine HenselianExtensionMap.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₄) _ (fun r => ⟨?_, fun hr => ?_⟩) σ (MonomialElements.norm_fourthNormalizer_mul_pushVariables_div_le_one Y)
    · have h0 := MonomialElements.nnnorm_le_one_of_mem_localRing X.C₄ r.2
      show ‖((r : K) : Ω)‖ ≤ 1
      exact_mod_cast h0
    · exact hr
  rw [Y.Q_eq b f hf]
  have h1 := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (X.h₄.hf b ⟨b, hb4⟩ rfl) _ hadm).1
  simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint] using h1

theorem norm_eq_of_sub_lt {x y : Ω} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have e : y = x + (y - x) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)]
  exact max_eq_left h.le

noncomputable def restrictToBase (Y : PushedValuation X) : K →ₐ[k] Ω := Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))

theorem restrictToBase_apply (Y : PushedValuation X) (z : K) : restrictToBase Y z = Y.Q (inclusion le_sup_left z) := rfl

theorem restrictToBase_mem_fieldRange (Y : PushedValuation X) (z : K) : restrictToBase Y z ∈ Y.Q.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩

theorem mem_of_mem_thirdChart_localRing {z : Ω} (hz : z ∈ X.C₃.R) : z ∈ K := MonomialElements.mem_of_mem_localRing X.C₃ hz

theorem norm_le_one_of_mem_localRing {C : MonomialChart (normValuation Ω) K} {z : Ω} (hz : z ∈ C.R) : ‖z‖ ≤ 1 := by
  have := MonomialElements.nnnorm_le_one_of_mem_localRing C hz; exact_mod_cast this

theorem norm_restrictToBase_sub_lt_one [CompleteSpace Ω] (Y : PushedValuation X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) : ‖restrictToBase Y z - z‖ < 1 :=
  norm_embedding_sub_lt_one Y ⟨z, hz⟩ _ rfl

theorem norm_restrictToBase_le_one [CompleteSpace Ω] (Y : PushedValuation X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) : ‖restrictToBase Y z‖ ≤ 1 := by
  have h1 : ‖restrictToBase Y z‖ ≤ max ‖restrictToBase Y z - z‖ ‖(z : Ω)‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (restrictToBase Y z - z) (z : Ω)
  exact h1.trans (max_le (norm_restrictToBase_sub_lt_one Y z hz).le (norm_le_one_of_mem_localRing hz))

theorem norm_restrictToBase_lt_one [CompleteSpace Ω] (Y : PushedValuation X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) (h : ‖(z : Ω)‖ < 1) :
    ‖restrictToBase Y z‖ < 1 := by
  have h1 : ‖restrictToBase Y z‖ ≤ max ‖restrictToBase Y z - z‖ ‖(z : Ω)‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (restrictToBase Y z - z) (z : Ω)
  exact h1.trans_lt (max_lt (norm_restrictToBase_sub_lt_one Y z hz) h)

theorem norm_restrictToBase_eq_one [CompleteSpace Ω] (Y : PushedValuation X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) (h : ‖(z : Ω)‖ = 1) :
    ‖restrictToBase Y z‖ = 1 := by
  have := norm_restrictToBase_sub_lt_one Y z hz
  rw [← h]; exact norm_eq_of_sub_lt (by rw [h]; exact this)

theorem norm_restrictToBase_of_isMonomial [CompleteSpace Ω] (Y : PushedValuation X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) (hm : X.C₃.IsMonomial (z : Ω)) :
    ‖restrictToBase Y z‖ = ‖(z : Ω)‖ :=
  MonomialElements.norm_embedding_eq_of_isMonomial Y ⟨z, hz⟩ hm _ rfl

theorem restrictToBase_ne_zero (Y : PushedValuation X) (z : K) (h : (z : Ω) ≠ 0) : restrictToBase Y z ≠ 0 := by
  intro h0
  have : z = 0 := (map_eq_zero_iff (restrictToBase Y) (restrictToBase Y).toRingHom.injective).1 h0
  exact h (by rw [this]; rfl)

section
variable {L' : IntermediateField k Ω} (R : MonomialChart (normValuation Ω) L')

theorem monomialCoordinates_mem (l : Fin X.C₃.r) : X.C₃.x l ∈ K := mem_of_mem_thirdChart_localRing (X.C₃.x_mem l).1
theorem parameters_mem (l : Fin X.C₃.c) : X.C₃.y l ∈ K := mem_of_mem_thirdChart_localRing (X.C₃.y_mem l).1

theorem restrictToBase_mem_localRing [CompleteSpace Ω] (Y : PushedValuation X) (B : Subalgebra k Ω)
    (hB : (X.C₃.R : Set Ω) = localizationSetAtCenter (normValuation Ω) B) (s : Finset Ω) (hs : Algebra.adjoin k (s : Set Ω) = B)
    (hsR : ∀ z ∈ s, ∀ hz : z ∈ K, restrictToBase Y ⟨z, hz⟩ ∈ R.R) :
    ∀ z : K, (z : Ω) ∈ X.C₃.R → restrictToBase Y z ∈ R.R := by
  have hBR : ∀ z ∈ B, z ∈ X.C₃.R := fun z hz => by
    rw [← SetLike.mem_coe, hB]; exact ⟨z, hz, 1, one_mem _, by simp, by simp⟩
  let T : Subalgebra k Ω := (R.R.comap (restrictToBase Y)).map K.val
  have hBT : B ≤ T := by
    rw [← hs]; refine Algebra.adjoin_le ?_
    intro z hz
    have hzK : z ∈ K := mem_of_mem_thirdChart_localRing (hBR z (by rw [← hs]; exact Algebra.subset_adjoin hz))
    exact ⟨⟨z, hzK⟩, hsR z hz hzK, rfl⟩
  have hBq : ∀ z (hz : z ∈ B), restrictToBase Y ⟨z, mem_of_mem_thirdChart_localRing (hBR z hz)⟩ ∈ R.R := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hBT hz
    have : y = ⟨z, mem_of_mem_thirdChart_localRing (hBR z hz)⟩ := Subtype.ext hyz
    rw [← this]; exact hy
  intro f hf
  have hf' : (f : Ω) ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hB]; exact hf
  obtain ⟨g, hg, h, hh, hh1, hfe⟩ := hf'
  have hgK := mem_of_mem_thirdChart_localRing (hBR g hg)
  have hhK := mem_of_mem_thirdChart_localRing (hBR h hh)
  have hfe' : f = ⟨g, hgK⟩ / ⟨h, hhK⟩ := Subtype.ext (by rw [hfe]; rfl)
  rw [hfe', map_div₀, div_eq_mul_inv]
  have h1 : ‖h‖ = 1 := by have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hh1; simpa using this
  have hq1 : ‖restrictToBase Y ⟨h, hhK⟩‖₊ = 1 := by
    have := norm_restrictToBase_eq_one Y ⟨h, hhK⟩ (hBR h hh) h1
    exact Subtype.ext this
  exact R.R.mul_mem (hBq g hg) (MonomialElements.inv_mem_localRing_of_nnnorm_eq_one R (hBq h hh) hq1)

theorem isMultipleOfFullMonomial_restrictToBase (Y : PushedValuation X) (hR : ∀ z : K, (z : Ω) ∈ X.C₃.R → restrictToBase Y z ∈ R.R)
    (hx : ∀ l, R.IsMultipleOfFullMonomial (restrictToBase Y ⟨X.C₃.x l, monomialCoordinates_mem l⟩)) (hy : ∀ l, R.IsMultipleOfFullMonomial (restrictToBase Y ⟨X.C₃.y l, parameters_mem l⟩)) :
    ∀ z : K, (z : Ω) ∈ X.C₃.R → ‖(z : Ω)‖ < 1 → R.IsMultipleOfFullMonomial (restrictToBase Y z) := by
  intro z hz hz1
  have hw : normValuation Ω (z : Ω) < 1 := by
    show ‖(z : Ω)‖₊ < 1
    exact_mod_cast hz1
  obtain ⟨α, β, hα, hβ, he⟩ := X.C₃.max_eq z hz hw
  have hze : z = ∑ i, (⟨α i, mem_of_mem_thirdChart_localRing (hα i)⟩ : K) * ⟨X.C₃.x i, monomialCoordinates_mem i⟩ +
      ∑ j, (⟨β j, mem_of_mem_thirdChart_localRing (hβ j)⟩ : K) * ⟨X.C₃.y j, parameters_mem j⟩ := Subtype.ext (by simp [he])
  unfold MonomialChart.IsMultipleOfFullMonomial at hx hy ⊢
  rw [hze, map_add, map_sum, map_sum, add_div, Finset.sum_div, Finset.sum_div]
  refine R.R.add_mem (R.R.sum_mem fun i _ => ?_) (R.R.sum_mem fun j _ => ?_)
  · rw [map_mul, mul_div_assoc]; exact R.R.mul_mem (hR _ (hα i)) (hx i)
  · rw [map_mul, mul_div_assoc]; exact R.R.mul_mem (hR _ (hβ j)) (hy j)

theorem isMonomial_restrictToBase [CompleteSpace Ω] (Y : PushedValuation X) (hR : ∀ z : K, (z : Ω) ∈ X.C₃.R → restrictToBase Y z ∈ R.R)
    (hxm : ∀ l, R.IsMonomial (restrictToBase Y ⟨X.C₃.x l, monomialCoordinates_mem l⟩)) :
    ∀ z : K, X.C₃.IsMonomial (z : Ω) → R.IsMonomial (restrictToBase Y z) := by
  intro z hm
  obtain ⟨e, he, he1, m, hzm⟩ := hm
  have heK := mem_of_mem_thirdChart_localRing he
  have hze : z = (⟨e, heK⟩ : K) * ∏ i, (⟨X.C₃.x i, monomialCoordinates_mem i⟩ : K) ^ m i := Subtype.ext (by
    rw [hzm, MulMemClass.coe_mul, IntermediateField.coe_prod]; congr 1)
  rw [hze, map_mul, map_prod]
  have h1 : ‖e‖ = 1 := by have := congrArg (fun x : ℝ≥0 => (x : ℝ)) he1; simpa using this
  refine MonomialElements.isMonomial_mul R (MonomialElements.isMonomial_of_nnnorm_eq_one R (hR _ he) (Subtype.ext (norm_restrictToBase_eq_one Y ⟨e, heK⟩ he h1)))
    (MonomialElements.isMonomial_prod R _ _ fun i _ => ?_)
  rw [map_zpow₀]; exact MonomialElements.isMonomial_zpow R (hxm i) _

end

end LaterGaussExtension
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
