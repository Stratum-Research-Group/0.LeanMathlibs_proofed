import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedValuationInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.TorusStableLaterChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EmbeddingNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LogScale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtensionToCenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace GaussBaseField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem norm_embedding_sub_lt_one [CompleteSpace Ω] (Y : PushedValuationData X) (b : chartSubring X.C₃) (f : adjoinParams K ![Y.u])
    (hf : (f : Ω) = ((b : K) : Ω)) : ‖Y.Q f - ((b : K) : Ω)‖ < 1 := by
  have hb4 : ((b : K) : Ω) ∈ X.C₄.R := X.h₄.le.1.1 b.2
  set σ : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) with hσ
  have hadm : IsAdmissiblePoint (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₄) X.e) (evalPoint (restrictPoint K.val (chartSubring X.C₄)) σ) := by
    refine ExtensionTransfer.isAdmissiblePoint_evalPoint_of_norm_le_one (v := restrictValuation (normValuation Ω) K) (chartSubring X.C₄) _ (fun r => ⟨?_, fun hr => ?_⟩) σ (MonomialElements.norm_fourthScale_mul_letterVar_div_le_one Y)
    · have h0 := MonomialElements.nnnorm_le_one_of_mem_chart_ring X.C₄ r.2
      show ‖((r : K) : Ω)‖ ≤ 1
      exact_mod_cast h0
    · exact hr
  rw [Y.Q_eq b f hf]
  have h1 := (IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (X.h₄.hf b ⟨b, hb4⟩ rfl) _ hadm).1
  simpa [evalPoint, restrictPoint] using h1

theorem norm_eq_of_sub_lt {x y : Ω} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have e : y = x + (y - x) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)]
  exact max_eq_left h.le

noncomputable def restrictToBase (Y : PushedValuationData X) : K →ₐ[k] Ω := Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinParams K ![Y.u]))

theorem restrictToBase_apply (Y : PushedValuationData X) (z : K) : restrictToBase Y z = Y.Q (inclusion le_sup_left z) := rfl

theorem restrictToBase_mem_fieldRange (Y : PushedValuationData X) (z : K) : restrictToBase Y z ∈ Y.Q.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩

theorem mem_of_mem_thirdChart_ring {z : Ω} (hz : z ∈ X.C₃.R) : z ∈ K := MonomialElements.mem_of_mem_chart_ring X.C₃ hz

theorem norm_le_one_of_mem_ring {C : ValuationChart (normValuation Ω) K} {z : Ω} (hz : z ∈ C.R) : ‖z‖ ≤ 1 := by
  have := MonomialElements.nnnorm_le_one_of_mem_chart_ring C hz; exact_mod_cast this

theorem norm_restrictToBase_sub_lt_one [CompleteSpace Ω] (Y : PushedValuationData X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) : ‖restrictToBase Y z - z‖ < 1 :=
  norm_embedding_sub_lt_one Y ⟨z, hz⟩ _ rfl

theorem norm_restrictToBase_le_one [CompleteSpace Ω] (Y : PushedValuationData X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) : ‖restrictToBase Y z‖ ≤ 1 := by
  have h1 : ‖restrictToBase Y z‖ ≤ max ‖restrictToBase Y z - z‖ ‖(z : Ω)‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (restrictToBase Y z - z) (z : Ω)
  exact h1.trans (max_le (norm_restrictToBase_sub_lt_one Y z hz).le (norm_le_one_of_mem_ring hz))

theorem norm_restrictToBase_lt_one [CompleteSpace Ω] (Y : PushedValuationData X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) (h : ‖(z : Ω)‖ < 1) :
    ‖restrictToBase Y z‖ < 1 := by
  have h1 : ‖restrictToBase Y z‖ ≤ max ‖restrictToBase Y z - z‖ ‖(z : Ω)‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (restrictToBase Y z - z) (z : Ω)
  exact h1.trans_lt (max_lt (norm_restrictToBase_sub_lt_one Y z hz) h)

theorem norm_restrictToBase_eq_one [CompleteSpace Ω] (Y : PushedValuationData X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) (h : ‖(z : Ω)‖ = 1) :
    ‖restrictToBase Y z‖ = 1 := by
  have := norm_restrictToBase_sub_lt_one Y z hz
  rw [← h]; exact norm_eq_of_sub_lt (by rw [h]; exact this)

theorem norm_restrictToBase_eq_of_isMonomial [CompleteSpace Ω] (Y : PushedValuationData X) (z : K) (hz : (z : Ω) ∈ X.C₃.R) (hm : X.C₃.IsMonomial (z : Ω)) :
    ‖restrictToBase Y z‖ = ‖(z : Ω)‖ :=
  MonomialElements.norm_embedding_eq_of_isMonomial Y ⟨z, hz⟩ hm _ rfl

theorem restrictToBase_ne_zero (Y : PushedValuationData X) (z : K) (h : (z : Ω) ≠ 0) : restrictToBase Y z ≠ 0 := by
  intro h0
  have : z = 0 := (map_eq_zero_iff (restrictToBase Y) (restrictToBase Y).toRingHom.injective).1 h0
  exact h (by rw [this]; rfl)

section
variable {L' : IntermediateField k Ω} (R : ValuationChart (normValuation Ω) L')

theorem boundaryCoord_mem (l : Fin X.C₃.r) : X.C₃.x l ∈ K := mem_of_mem_thirdChart_ring (X.C₃.x_mem l).1
theorem interiorCoord_mem (l : Fin X.C₃.c) : X.C₃.y l ∈ K := mem_of_mem_thirdChart_ring (X.C₃.y_mem l).1
theorem complementCoord_mem : X.C₃.x0 ∈ K := mem_of_mem_thirdChart_ring X.C₃.x0_mem.1

theorem restrictToBase_mem_ring_of_generators [CompleteSpace Ω] (Y : PushedValuationData X) (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hB : (X.C₃.R : Set Ω) = localizationAtCenter (normValuation Ω) B) (s : Finset Ω) (hs : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (s : Set Ω) = B)
    (hsR : ∀ z ∈ s, ∀ hz : z ∈ K, restrictToBase Y ⟨z, hz⟩ ∈ R.R) :
    ∀ z : K, (z : Ω) ∈ X.C₃.R → restrictToBase Y z ∈ R.R := by
  have hBR : ∀ z ∈ B, z ∈ X.C₃.R := fun z hz => by
    rw [← SetLike.mem_coe, hB]; exact ⟨z, hz, 1, one_mem _, by simp, by simp⟩
  let T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := (R.R.comap ((restrictToBase Y).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (K.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))
  have hBT : B ≤ T := by
    rw [← hs]; refine Algebra.adjoin_le ?_
    intro z hz
    have hzK : z ∈ K := mem_of_mem_thirdChart_ring (hBR z (by rw [← hs]; exact Algebra.subset_adjoin hz))
    exact ⟨⟨z, hzK⟩, hsR z hz hzK, rfl⟩
  have hBq : ∀ z (hz : z ∈ B), restrictToBase Y ⟨z, mem_of_mem_thirdChart_ring (hBR z hz)⟩ ∈ R.R := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hBT hz
    have : y = ⟨z, mem_of_mem_thirdChart_ring (hBR z hz)⟩ := Subtype.ext hyz
    rw [← this]; exact hy
  intro f hf
  have hf' : (f : Ω) ∈ localizationAtCenter (normValuation Ω) B := by rw [← hB]; exact hf
  obtain ⟨g, hg, h, hh, hh1, hfe⟩ := hf'
  have hgK := mem_of_mem_thirdChart_ring (hBR g hg)
  have hhK := mem_of_mem_thirdChart_ring (hBR h hh)
  have hfe' : f = ⟨g, hgK⟩ / ⟨h, hhK⟩ := Subtype.ext (by rw [hfe]; rfl)
  rw [hfe', map_div₀, div_eq_mul_inv]
  have h1 : ‖h‖ = 1 := by have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hh1; simpa using this
  have hq1 : ‖restrictToBase Y ⟨h, hhK⟩‖₊ = 1 := by
    have := norm_restrictToBase_eq_one Y ⟨h, hhK⟩ (hBR h hh) h1
    exact Subtype.ext this
  exact R.R.mul_mem (hBq g hg) (MonomialElements.inv_mem_chart_ring_of_norm_eq_one R (hBq h hh) hq1)

theorem restrictToBase_isGroundMaximalIdealMultiple (Y : PushedValuationData X) (hR : ∀ z : K, (z : Ω) ∈ X.C₃.R → restrictToBase Y z ∈ R.R)
    (hx0 : R.IsGroundMaximalIdealMultiple (restrictToBase Y ⟨X.C₃.x0, complementCoord_mem⟩))
    (hx : ∀ l, R.IsGroundMaximalIdealMultiple (restrictToBase Y ⟨X.C₃.x l, boundaryCoord_mem l⟩)) (hy : ∀ l, R.IsGroundMaximalIdealMultiple (restrictToBase Y ⟨X.C₃.y l, interiorCoord_mem l⟩)) :
    ∀ z : K, (z : Ω) ∈ X.C₃.R → ‖(z : Ω)‖ < 1 → R.IsGroundMaximalIdealMultiple (restrictToBase Y z) := by
  intro z hz hz1
  have hw : normValuation Ω (z : Ω) < 1 := by
    show ‖(z : Ω)‖₊ < 1
    exact_mod_cast hz1
  obtain ⟨ϖ, a₀, a', α, β, hϖ, ha₀, ha', hα, hβ, he⟩ := X.C₃.max_eq z hz hw
  have hze : z = algebraMap k K ϖ * (⟨a₀, mem_of_mem_thirdChart_ring ha₀⟩ : K) + (⟨a', mem_of_mem_thirdChart_ring ha'⟩ : K) * ⟨X.C₃.x0, complementCoord_mem⟩ +
      ∑ i, (⟨α i, mem_of_mem_thirdChart_ring (hα i)⟩ : K) * ⟨X.C₃.x i, boundaryCoord_mem i⟩ +
      ∑ j, (⟨β j, mem_of_mem_thirdChart_ring (hβ j)⟩ : K) * ⟨X.C₃.y j, interiorCoord_mem j⟩ := Subtype.ext (by simp [he])
  rw [hze, map_add, map_add, map_add, map_sum, map_sum]
  refine ((ValuationChart.IsGroundMaximalIdealMultiple.add ?_ ?_).add (ValuationChart.IsGroundMaximalIdealMultiple.sum _ fun i _ => ?_)).add (ValuationChart.IsGroundMaximalIdealMultiple.sum _ fun j _ => ?_)
  · rw [map_mul, AlgHom.commutes]; exact ⟨ϖ, hϖ, _, hR _ ha₀, rfl⟩
  · rw [map_mul]; exact hx0.mul_left (hR _ ha')
  · rw [map_mul]; exact (hx i).mul_left (hR _ (hα i))
  · rw [map_mul]; exact (hy j).mul_left (hR _ (hβ j))

theorem restrictToBase_isMonomial [CompleteSpace Ω] (Y : PushedValuationData X) (hR : ∀ z : K, (z : Ω) ∈ X.C₃.R → restrictToBase Y z ∈ R.R)
    (hxm : ∀ l, R.IsMonomial (restrictToBase Y ⟨X.C₃.x l, boundaryCoord_mem l⟩)) :
    ∀ z : K, X.C₃.IsMonomial (z : Ω) → R.IsMonomial (restrictToBase Y z) := by
  intro z hm
  obtain ⟨γ, hγ, e, he, he1, m, hzm⟩ := hm
  have heK := mem_of_mem_thirdChart_ring he
  have hze : z = algebraMap k K γ * (⟨e, heK⟩ : K) * ∏ i, (⟨X.C₃.x i, boundaryCoord_mem i⟩ : K) ^ m i := Subtype.ext (by
    rw [hzm, MulMemClass.coe_mul, MulMemClass.coe_mul, IntermediateField.coe_prod]; congr 1)
  rw [hze, map_mul, map_mul, map_prod, AlgHom.commutes]
  have h1 : ‖e‖ = 1 := by have := congrArg (fun x : ℝ≥0 => (x : ℝ)) he1; simpa using this
  refine MonomialElements.isMonomial_mul R (MonomialElements.isMonomial_mul R (R.isMonomial_algebraMap hγ)
    (MonomialElements.isMonomial_of_norm_eq_one R (hR _ he) (Subtype.ext (norm_restrictToBase_eq_one Y ⟨e, heK⟩ he h1)))) (MonomialElements.isMonomial_prod R _ _ fun i _ => ?_)
  rw [map_zpow₀]; exact MonomialElements.isMonomial_zpow R (hxm i) _

end

end GaussBaseField
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
