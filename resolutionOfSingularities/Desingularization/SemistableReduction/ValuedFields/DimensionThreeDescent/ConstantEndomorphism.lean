import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.WoundPresentation
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.SphericallyComplete
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
open Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.NormPreservingMaps

theorem terminalDomain_of_constantEndomorphism {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hL0 : constantEndomorphism k p) (hL1 : linearEndomorphism k p) (hTr : genericTrace k p) : AffineSemistableModels.TerminalDomain k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hsj Y hjs hjn _hdeck F Δ hO hW
  obtain ⟨r, c, h, hsup, hint, I₀, hI₀, hI₀1⟩ := hL0 K P v η n t s j hj hv hfr hsj Y hjs hjn F Δ hW
  set τ : Fin j → P := fun m => η (t (Fin.castLE hj m)) with hτ
  set Γ := valueGroup Y.T.Φ τ with hΓ
  obtain ⟨T, hT⟩ := hL1 K P v η n t s j hj hv hfr hsj Y hjs F Δ hO hW Γ (fun g hg => hg) r c h hsup
  set f := ∑ a, c a • Y.T.H.ex ⟨h a, trivial⟩ with hf
  have : CompleteSpace P := completeSpace_of_sphericallyComplete Y.T.big.sph
  have hrestr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f := isRestricted_sum_smul c _ (fun a => Y.T.H.restr _)
  obtain ⟨z, g, hz, hgG, hgW, hgη, hS⟩ :=
    hTr K P v η hfr.vff hfr.thick hv n j (n - j) Y.T hO f hrestr hint ⟨I₀, hI₀, hI₀1⟩ T
  have hgΓ : g ∈ Γ := by
    refine ⟨hgG, hgW, fun m => ?_⟩
    show g (η (t (Fin.castLE hj m))) = η (t (Fin.castLE hj m))
    rw [hgη, Y.T.H.base ⟨t (Fin.castLE hj m), trivial⟩ (by
      rw [Y.B₀_eq]; exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.2, rfl⟩), eval_C]
  obtain ⟨x, hxT, hx⟩ := hT g⁻¹ (Γ.inv_mem hgΓ)
  have hev : evalAt z f = ∑ a, c a * g (η (h a)) := by
    rw [hf, eval_sum_smul c _ (fun a => Y.T.H.restr _) z hz]
    simp only [hgη]
  have hfle : ‖evalAt z f‖ ≤ 1 := EtaleNewton.norm_eval_le zero_le_one hint z hz
  have key : ‖evalAt z f - g x‖ < 1 := by
    have e : evalAt z f - g x = g (∑ a, g⁻¹ (c a) * η (h a) - x) := by
      rw [hev, map_sub, map_sum]
      simp only [map_mul, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    rw [e, mem_iff_norm hgG]; exact hx
  have hx1 : ‖x‖ ≤ 1 := by
    rw [← mem_iff_norm hgG x]
    have e : g x = evalAt z f + -(evalAt z f - g x) := by ring
    rw [e]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hfle ?_)
    rw [norm_neg]; exact key.le
  have hgx : ‖g x - x‖ < 1 := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · exact lt_of_lt_of_le (hgG x hx0) hx1
  have h1 := hS x hxT
  have e : evalAt z f - x = (evalAt z f - g x) + (g x - x) := by ring
  have := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt key hgx)
  rw [← e] at this
  linarith

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
