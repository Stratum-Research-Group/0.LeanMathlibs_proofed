import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PointValuationSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableIdealPresentations
open scoped BigOperators NNReal
open MvPowerSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem spread_eq_formSpace {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {X : ModelSpace g.vE K} (s : FormModel L X) : s.𝒳 = L.formSpace X := by
  ext S
  constructor
  · intro hS
    obtain ⟨R, hR, rfl⟩ := s.loc S hS
    exact ⟨R, hR, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    exact s.sub R hR

theorem isCosupportedIn_uniformizerIdeal {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {W : ModelSpace L.valuation L.FormField} {𝔰 : IdealSheaf L.valuation L.FormField}
    (h : ContainsUniformizerPow L W 𝔰) : IsCosupportedIn W 𝔰 L.uniformizerIdeal := by
  obtain ⟨n, hn⟩ := h
  intro S hS f hf
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
  refine ⟨S.mul_mem a.2 (uniformizerForm_mem_functionFieldForm_subalgebra L S), n, ?_⟩
  have hm := Submodule.smul_mem (Submodule.span S (𝔰 S)) (a ^ n) (Submodule.subset_span (hn S hS))
  rw [Subalgebra.smul_def, smul_eq_mul] at hm ⊢
  rw [mul_pow]
  exact hm

theorem isCoherentIdealSheaf_congr {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K] {W : ModelSpace vk K} {J J' : IdealSheaf vk K}
    (h : ∀ R ∈ W, J R = J' R) (hJ : IsCoherentIdealSheaf W J) : IsCoherentIdealSheaf W J' := fun A hA hsub =>
  let ⟨S, a, b, c, d⟩ := hJ A hA hsub
  ⟨S, a, b, c, fun R hR => (h R (hsub hR)).symm.trans (d R hR)⟩

theorem pullback_boundaryIdeal_subset_span_uniformizer (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) {R : Subalgebra g.vE.integer A.K} :
    pullback A.variety A.F.π R ⊆ span R {algebraMap g.Eb A.K g.π} := by
  have hϖ : algebraMap g.Eb A.K A.F.ϖ ∈ span R {algebraMap g.Eb A.K g.π} := by
    have hv : g.vE (A.F.ϖ / g.π) ≤ 1 := by
      have h1 : g.vE A.F.ϖ = g.vE g.π := by
        apply NNReal.coe_injective
        rw [A.F.nrm, g.nrm]
      rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 g.π_ne)]
    have e : algebraMap g.Eb A.K A.F.ϖ = algebraMap g.Eb A.K (A.F.ϖ / g.π) * algebraMap g.Eb A.K g.π := by
      rw [← map_mul, div_mul_cancel₀ _ g.π_ne]
    rw [e]
    have hm := Submodule.smul_mem (Submodule.span R {algebraMap g.Eb A.K g.π})
      (⟨_, R.algebraMap_mem (⟨A.F.ϖ / g.π, hv⟩ : g.vE.integer)⟩ : R) (Submodule.subset_span rfl)
    rw [Subalgebra.smul_def, smul_eq_mul] at hm
    exact hm
  apply Submodule.span_le.2
  rintro f ⟨R₀, hR₀, hd, hf⟩
  rw [A.F.const R₀ hR₀] at hf
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
  have hm := Submodule.smul_mem (Submodule.span R {algebraMap g.Eb A.K g.π}) (⟨_, hd.1 r.2⟩ : R) hϖ
  rw [Subalgebra.smul_def, smul_eq_mul] at hm
  rw [Subalgebra.smul_def, smul_eq_mul]
  exact hm

end Desingularization.SemistableReduction.LevelIdeals
