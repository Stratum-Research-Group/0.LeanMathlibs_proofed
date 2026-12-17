import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PaddedCoefficients
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeierstrassAffine

theorem exists_root_extension_of_isComplete {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : tateAlgebra.{u}) : IsAffineCurveData k p := by
  intro K P _ _ _ _ _ _ v η j U _ G
  classical
  have : CompleteSpace P := isComplete_of_sphericallyComplete U.big.sph
  have : IsAlgClosed P := U.big.ac
  obtain ⟨cι, hcι, hι⟩ := G.ι_near
  set E : Subfield P := G.ι.fieldRange with hEdef
  have hE : IsClosed (E : Set P) := isClosed_range G.ι hcι hι U.sph
  have hP0 : U.P₀ ≤ E := le_range G.ι hcι hι U.scal.1 U.le₁
  have hιE : ∀ g, G.ι g ∈ E := fun g => ⟨g, rfl⟩
  have hEC : E.toSubring ≤ G.C := by
    rintro y ⟨g, rfl⟩
    exact G.ι_mem g
  have hEA : ∀ e ∈ E, e ∈ U.AA := fun e he => G.le (hEC he)
  have hval : ∀ ρ : ℝ, 0 ≤ ρ → ∃ l ∈ E, ‖l‖ = ρ := fun ρ hρ => by
    obtain ⟨l, hl, hln⟩ := U.scal.2 ρ hρ
    exact ⟨l, hP0 hl, hln⟩
  obtain ⟨D', a₀, ha₀, hx⟩ := coeff_padded G.C U.x G.int
  have hdec := exists_decomposition U.aff E hEA G.ι hιE hcι hι a₀ (fun ν => G.le (ha₀ ν).1)
    (fun a i => finProdFinEquiv (a, i)) hx hE (fun ν => (ha₀ ν).2)
  have hw : ∀ J, ‖weightVector (D' + 1) U.x J‖ ≤ 1 := fun J => norm_weierstrass_le U.x (fun a => (U.aff.1 a).2) _
  refine ⟨hE, orthogonalBasis_range G.ι hcι hι U.u U.opb, hP0, fun a => ?_, ?_, ?_, ?_⟩
  · obtain ⟨f, hmon, hcoef, hroot⟩ := G.int a
    exact isIntegral_of_bounded U.aff (fun y hy => G.le hy) U.I U.I_eq G.Cb G.Cb_eq a f hmon hcoef hroot
  · obtain ⟨t, a, ha⟩ := affineSubspace_isComplete hT G.C G.closed E hE hEC hval a₀ ha₀ (weightVector (D' + 1) U.x) hw
      (fun y hy => hdec y (G.le hy))
    exact ⟨_, a, ha⟩
  · intro xg hg
    refine good_of_extension (D := D' + 1) G.le G.ι G.ι_mem hcι hι U.x (fun a => (U.aff.1 a).1) G.int ?_ xg hg
    intro z hz
    obtain ⟨Z, hZr, hZc, hZe⟩ := hdec z hz
    refine ⟨fun J => evalAt a₀ (Z J), fun J => ⟨?_, ?_⟩, hZe⟩
    · exact eval_mem G.C G.closed a₀ (fun ν => (ha₀ ν).1) _ fun I => hEC (hZc J I).1
    · exact norm_eval_le (fun ν => (ha₀ ν).2) (norm_nonneg _) fun I => (hZc J I).2
  · intro x' hx'
    exact good_of_residue G.le G.ι G.ι_mem hcι hι U.aff.2.2.1 x' hx'

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
