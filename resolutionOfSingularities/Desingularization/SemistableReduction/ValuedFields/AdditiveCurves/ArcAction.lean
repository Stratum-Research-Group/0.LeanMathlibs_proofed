import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RealValueGroup
open scoped NNReal
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Arcs

theorem exists_action_of_arc {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hopb : ExistsAdaptedBasis k p) (htay : TaylorExpansion k p) : ArcToAction k := by
  intro K _ _ v hvff hthick P _ _ _ hbig η φ Λ hη harc hrows hnn hgrp
  have : CompleteSpace P := complete_of_sphericallyComplete hbig.sph
  obtain ⟨θ, c', hc0, hc1, hθ0, hkey, hnull, n, τ, hsep, hpoly⟩ :=
    exists_theta hopb htay v hvff.1 hthick η φ Λ hη harc hrows
  obtain ⟨cG, hcG0, hcG1, hgr⟩ := real_group v η φ Λ θ c' hη harc hc0 hc1 hkey hnull hgrp
  have hΛ := harc.pos
  set Λ' : NNReal := ⟨Λ, hΛ.le⟩ with hΛ'
  have hΛc : (Λ' : ℝ) = Λ := rfl
  refine ⟨θ, Λ', ⟨?_, hθ0, ?_, ?_, ?_, ?_⟩, ?_, n, τ, hsep, hpoly⟩
  · rw [← NNReal.coe_pos, hΛc]; exact hΛ
  · intro g hg m hm
    rw [← NNReal.coe_lt_coe]; push_cast; rw [hΛc]
    exact theta_mem v η φ Λ θ c' hη harc hc1 hkey g hg m hm
  · refine ⟨cG.toNNReal, Real.toNNReal_lt_one.2 hcG1, fun g l m => ?_⟩
    rw [← NNReal.coe_le_coe]; push_cast; rw [Real.coe_toNNReal _ hcG0, hΛc, ← hη]
    exact hgr g l m
  · intro Λ₁ hΛ₁
    have hΛ₁' : Λ < (Λ₁ : ℝ) := by rw [← hΛc]; exact_mod_cast hΛ₁
    obtain ⟨g, hg, m, hm, hle⟩ := theta_exits v η φ Λ θ c' hη harc hc0 hc1 hkey hnn Λ₁ hΛ₁'
    exact ⟨g, hg, m, hm, by exact_mod_cast hle⟩
  · intro c hc
    obtain ⟨g, hg, m, hm, hlt⟩ := theta_maximal v η φ Λ θ c' hη harc hc0 hc1 hkey hnn c c.2
      (by exact_mod_cast hc)
    refine ⟨g, hg, m, hm, ?_⟩
    rw [← NNReal.coe_lt_coe]; push_cast; rw [hΛc]
    exact hlt
  · intro g
    rw [← NNReal.tendsto_coe]
    push_cast
    rw [hΛc, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hnull g (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm => ?_⟩
    have h1 := hN m hm
    rw [coeff_map_eta, hη] at h1
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
