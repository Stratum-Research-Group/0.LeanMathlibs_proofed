import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.CommonDegreeIntegralRelation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation

theorem approxSubringIsAffinoid_of_tateDivisionWithBounds {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : TateDivisionWithBounds.{u}) : ApproxSubringIsAffinoid k p := by
  intro K P _ _ _ _ _ _ v η j U _ G
  classical
  have : CompleteSpace P := completeSpace_of_sphericallyComplete U.big.sph
  have : IsAlgClosed P := U.big.ac
  obtain ⟨cι, hcι, hι⟩ := G.ι_near
  set E : Subfield P := G.ι.fieldRange with hEdef
  have hE : IsClosed (E : Set P) := isClosed_fieldRange_of_sphericallyComplete G.ι hcι hι U.sph
  have hP0 : U.P₀ ≤ E := le_fieldRange_iota G.ι hcι hι U.scal.1 U.le₁
  have hιE : ∀ g, G.ι g ∈ E := fun g => ⟨g, rfl⟩
  have hEC : E.toSubring ≤ G.subring := by
    rintro y ⟨g, rfl⟩
    exact G.ι_mem g
  have hELeAA : ∀ e ∈ E, e ∈ U.AA := fun e he => G.le (hEC he)
  have hval : ∀ ρ : ℝ, 0 ≤ ρ → ∃ l ∈ E, ‖l‖ = ρ := fun ρ hρ => by
    obtain ⟨l, hl, hln⟩ := U.scal.2 ρ hρ
    exact ⟨l, hP0 hl, hln⟩
  obtain ⟨D', a₀, ha₀, hx⟩ := exists_common_degree_integral_relation G.subring U.x G.int
  have hdec := exists_eq_sum_evalAt_mul_monomialBasis U.aff E hELeAA G.ι hιE hcι hι a₀ (fun ν => G.le (ha₀ ν).1)
    (fun a i => finProdFinEquiv (a, i)) hx hE (fun ν => (ha₀ ν).2)
  have hw : ∀ J, ‖monomialBasis (D' + 1) U.x J‖ ≤ 1 :=
    fun J => norm_boundedMonomial_le_one U.x (fun a => (U.aff.1 a).2) _
  refine ⟨hE, isOrthonormalPBasis_fieldRange G.ι hcι hι U.u U.opb, hP0, fun a => ?_, ?_, ?_, ?_⟩
  · obtain ⟨f, hmon, hcoef, hroot⟩ := G.int a
    exact isIntegral_X_of_monic_eval_eq_zero U.aff (fun y hy => G.le hy) U.I U.I_eq G.Cb G.Cb_eq a f hmon hcoef hroot
  · obtain ⟨t, a, ha⟩ := exists_isAffinoidPresentation_of_decomposition hT G.subring G.closed E hE hEC hval a₀ ha₀ (monomialBasis (D' + 1) U.x) hw
      (fun y hy => hdec y (G.le hy))
    exact ⟨_, a, ha⟩
  · intro xg hg
    refine exists_isBoundedCloseToInclusion_extension (D := D' + 1) G.le G.ι G.ι_mem hcι hι U.x (fun a => (U.aff.1 a).1)
      G.int ?_ xg hg
    intro z hz
    obtain ⟨Z, hZr, hZc, hZe⟩ := hdec z hz
    refine ⟨fun J => Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (Z J), fun J => ⟨?_, ?_⟩, hZe⟩
    · exact evalAt_mem_of_isClosed G.subring G.closed a₀ (fun ν => (ha₀ ν).1) _ fun I => hEC (hZc J I).1
    · exact norm_evalAt_le (fun ν => (ha₀ ν).2) (norm_nonneg _) fun I => (hZc J I).2
  · intro x' hx'
    exact isBoundedCloseToInclusion_comp_inclusion G.le G.ι G.ι_mem hcι hι U.aff.2.2.1 x' hx'

end Desingularization.SemistableReduction.AnalyticFrames
