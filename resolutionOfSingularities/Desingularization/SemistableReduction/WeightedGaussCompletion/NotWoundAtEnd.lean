import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AdditivePolynomials.IntegralClassesAndOrbits
import Desingularization.SemistableReduction.WeightedGaussCompletion.NormPreservingStabilizer
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials
open Desingularization.SemistableReduction.AdditivePolynomials.NormPreservingStabilizer

theorem notWoundAtEnd_of_finiteResiduesOfOrbit {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hL0 : ExistsNonconstantIntegralClass k p) (hL1 : FiniteResiduesOfOrbit k p) (hTr : GenericPointsReachable k p) : AffinoidFrames.NotWoundAtEnd k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hsj Y hjs hjn _hdeck F Δ hO hW
  obtain ⟨r, c, h, hsup, hint, I₀, hI₀, hI₀1⟩ := hL0 K P v η n t s j hj hv hfr hsj Y hjs hjn F Δ hW
  set τ : Fin j → P := fun m => η (t (Fin.castLE hj m)) with hτ
  set Γ := normPreservingStabilizer Y.T.Φ τ with hΓ
  obtain ⟨T, hT⟩ := hL1 K P v η n t s j hj hv hfr hsj Y hjs F Δ hO hW Γ (fun g hg => hg) r c h hsup
  set f := ∑ a, c a • Y.T.H.ex ⟨h a, trivial⟩ with hf
  have : CompleteSpace P := completeSpace_of_sphericallyComplete Y.T.big.sph
  have hrestr : Desingularization.NonarchimedeanAnalysis.IsRestricted f := isRestr_sum_smul c _ (fun a => Y.T.H.restr _)
  obtain ⟨z, g, hz, hgG, hgW, hgη, hS⟩ :=
    hTr K P v η hfr.vff hfr.thick hv n j (n - j) Y.T hO f hrestr hint ⟨I₀, hI₀, hI₀1⟩ T
  have hgΓ : g ∈ Γ := by
    refine ⟨hgG, hgW, fun m => ?_⟩
    show g (η (t (Fin.castLE hj m))) = η (t (Fin.castLE hj m))
    rw [hgη, Y.T.H.base ⟨t (Fin.castLE hj m), trivial⟩ (by
      rw [Y.B₀_eq]; exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.2, rfl⟩), evalAt_C]
  obtain ⟨x, hxT, hx⟩ := hT g⁻¹ (Γ.inv_mem hgΓ)
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum z f = ∑ a, c a * g (η (h a)) := by
    rw [hf, evalAt_sum_smul c _ (fun a => Y.T.H.restr _) z hz]
    simp only [hgη]
  have hfle : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ 1 := Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.norm_evalTsum_le zero_le_one hint z hz
  have key : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f - g x‖ < 1 := by
    have e : Desingularization.NonarchimedeanAnalysis.evalTsum z f - g x = g (∑ a, g⁻¹ (c a) * η (h a) - x) := by
      rw [hev, map_sub, map_sum]
      simp only [map_mul, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    rw [e, norm_apply_of_inG hgG]; exact hx
  have hx1 : ‖x‖ ≤ 1 := by
    rw [← norm_apply_of_inG hgG x]
    have e : g x = Desingularization.NonarchimedeanAnalysis.evalTsum z f + -(Desingularization.NonarchimedeanAnalysis.evalTsum z f - g x) := by ring
    rw [e]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hfle ?_)
    rw [norm_neg]; exact key.le
  have hgx : ‖g x - x‖ < 1 := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · exact lt_of_lt_of_le (hgG x hx0) hx1
  have h1 := hS x hxT
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum z f - x = (Desingularization.NonarchimedeanAnalysis.evalTsum z f - g x) + (g x - x) := by ring
  have := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt key hgx)
  rw [← e] at this
  linarith

end Desingularization.SemistableReduction.AdditivePolynomials
