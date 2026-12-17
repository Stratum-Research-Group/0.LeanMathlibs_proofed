import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.LiftedTaylorSpan
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem hasOrthonormalFamily_model [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) : HasOrthonormalFamily L Y.S.M (n - j) := by
  classical
  set m := n - j
  have h0 : HasOrthonormalFamily L Y.S.M 0 := hasOrthonormalFamily_zero
  set s := Nat.findGreatest (HasOrthonormalFamily L Y.S.M) m with hs
  have hgs : HasOrthonormalFamily L Y.S.M s := Nat.findGreatest_spec (Nat.zero_le m) h0
  rcases (Nat.findGreatest_le (P := HasOrthonormalFamily L Y.S.M) m).lt_or_eq with hlt | heq
  · exfalso
    have hmax : ¬ HasOrthonormalFamily L Y.S.M (s + 1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self s) (Nat.succ_le_of_lt hlt)
    obtain ⟨y, hyW, hy, hON⟩ := hgs
    have hAI := algebraicIndependent_residue_of_norm_coeff_le_norm_eval L.K' y hy hON
    have hW := fun z (hz : InSpanOfImage L Y.S.M z) (hz1 : ‖z‖ ≤ 1) =>
      isAlgebraic_residue_of_not_hasOrthonormalFamily_succ hAI (fun y' hy' hAI' => norm_coeff_le_norm_eval_of_algebraicIndependent L.K' hv y' hy' hAI') hyW hy hmax hz hz1
    have hc := sub_le_of_algebraicIndependent_reduction hJ Z hv y hyW hy (algebraicIndependent_reduction_liftedTaylor hJ Z hv y hyW hy hON) hW
    omega
  · rw [← heq]
    exact hgs

theorem hasNormIndependentCoordinates_of_smoothModelHull [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) : Z.HasNormIndependentCoordinates := by
  obtain ⟨y, hyW, hy, hON⟩ := hasOrthonormalFamily_model hJ Z hv
  refine ⟨fun l => liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩, fun l => ⟨?_, hasIntegralCoeffs_liftedTaylor Z _ (hy l)⟩,
    fun G I => norm_coeff_le_supNorm_aeval_liftedTaylor hJ Z hv y hyW hy hON G I⟩
  obtain ⟨r, a, g, ha, hyl⟩ := hyW l
  show liftedTaylor Z _ ∈ _
  rw [liftedTaylor_eq_sum_smul_expansion Z a (fun i => baseField_le_firstVarsField L (ha i)) (fun i => (g i : K)) _ hyl]
  refine Submodule.sum_mem _ fun i _ => ?_
  have : a i • Z.H.ex ⟨(g i : K), trivial⟩ = (⟨a i, ha i⟩ : L.K') • Z.H.ex ⟨(g i : K), trivial⟩ := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

namespace Desingularization.LogResolution.DeckTransformations

theorem everyOriginHullIndependent {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    EveryOriginHullIndependent k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hvι hfr hsj hbig hSJ _ _ hst E L Y hJ Z
  refine OrthonormalFamilies.hasNormIndependentCoordinates_of_smoothModelHull hJ Z fun r hr => ?_
  obtain ⟨a, ha⟩ := hbig.onto r hr.le
  exact ⟨E.i a, L.le₁ a, by rw [E.iso, ha]⟩
end Desingularization.LogResolution.DeckTransformations
