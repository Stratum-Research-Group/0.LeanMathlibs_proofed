import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.SubtowerCombination
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem existsOrthonormalFamily_model [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.FullHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) : ExistsOrthonormalFamily L Y.S.M (n - j) := by
  classical
  set m := n - j
  have h0 : ExistsOrthonormalFamily L Y.S.M 0 := existsOrthonormalFamily_zero
  set s := Nat.findGreatest (ExistsOrthonormalFamily L Y.S.M) m with hs
  have hgs : ExistsOrthonormalFamily L Y.S.M s := Nat.findGreatest_spec (Nat.zero_le m) h0
  rcases (Nat.findGreatest_le (P := ExistsOrthonormalFamily L Y.S.M) m).lt_or_eq with hlt | heq
  · exfalso
    have hmax : ¬ ExistsOrthonormalFamily L Y.S.M (s + 1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self s) (Nat.succ_le_of_lt hlt)
    obtain ⟨y, hyW, hy, hON⟩ := hgs
    have hAI := algebraicIndependent_residue_of_orthonormal L.K' y hy hON
    have hW := fun z (hz : MemPointSpan L Y.S.M z) (hz1 : ‖z‖ ≤ 1) =>
      isAlgebraic_residue_of_not_existsOrthonormalFamily hAI (fun y' hy' hAI' => norm_coeff_le_norm_eval_of_algebraicIndependent_residue L.K' hv y' hy' hAI') hyW hy hmax hz hz1
    have hc := sub_le_of_algebraicIndependent_reduction_substTaylor hJ Z hv y hyW hy (algebraicIndependent_reduction_substTaylor hJ Z hv y hyW hy hON) hW
    omega
  · rw [← heq]
    exact hgs

theorem hasIndependentCoordinates [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.FullHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) : Z.HasIndependentCoordinates := by
  obtain ⟨y, hyW, hy, hON⟩ := existsOrthonormalFamily_model hJ Z hv
  refine ⟨fun l => substTaylor Z ⟨y l, mem_completedField_of_memPointSpan Y (hyW l)⟩, fun l => ⟨?_, isInt_substTaylor_of_norm_le_one Z _ (hy l)⟩,
    fun G I => norm_coeff_le_supN_aeval_substTaylor hJ Z hv y hyW hy hON G I⟩
  obtain ⟨r, a, g, ha, hyl⟩ := hyW l
  show substTaylor Z _ ∈ _
  rw [substTaylor_eq_sum_smul_expansion Z a (fun i => baseField_le_subtowerField L (ha i)) (fun i => (g i : K)) _ hyl]
  refine Submodule.sum_mem _ fun i _ => ?_
  have : a i • Z.H.ex ⟨(g i : K), trivial⟩ =
      (⟨a i, ha i⟩ : L.K') • Z.H.ex ⟨(g i : K), trivial⟩ := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies

namespace Desingularization.SemistableReduction.AffinoidFrames

theorem fullHullsHaveIndependentCoordinates {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    FullHullsHaveIndependentCoordinates k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hvι hfr hsj hbig hSJ hst E L Y hJ Z
  refine OrthonormalFamilies.hasIndependentCoordinates hJ Z fun r hr => ?_
  obtain ⟨a, ha⟩ := hbig.onto r hr.le
  exact ⟨E.i a, L.le₁ a, by rw [E.iso, ha]⟩
end Desingularization.SemistableReduction.AffinoidFrames
