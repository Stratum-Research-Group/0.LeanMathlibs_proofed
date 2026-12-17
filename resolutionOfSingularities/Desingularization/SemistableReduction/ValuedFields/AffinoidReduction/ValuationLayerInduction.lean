import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.FiniteSpanCardinality
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} {Y : TowerLayer L}

theorem property_top [Fact p.Prime] [CharP k p] (hJ : Y.IdealHull) (Z : Y.BaseHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) : IsAdmissible L Y.S.M (n - j) := by
  classical
  set m := n - j
  have h0 : IsAdmissible L Y.S.M 0 := isAdmissible_zero
  set s := Nat.findGreatest (IsAdmissible L Y.S.M) m with hs
  have hgs : IsAdmissible L Y.S.M s := Nat.findGreatest_spec (Nat.zero_le m) h0
  rcases (Nat.findGreatest_le (P := IsAdmissible L Y.S.M) m).lt_or_eq with hlt | heq
  · exfalso
    have hmax : ¬ IsAdmissible L Y.S.M (s + 1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self s) (Nat.succ_le_of_lt hlt)
    obtain ⟨y, hyW, hy, hON⟩ := hgs
    have hAI := linearIndependent_reduction_of_isOrthonormal L.K' y hy hON
    have hW := fun z (hz : IsOfWeight L Y.S.M z) (hz1 : ‖z‖ ≤ 1) =>
      isAlgebraic_of_isMaximal hAI (fun y' hy' hAI' => isOrthonormal_of_linearIndependent_reduction L.K' hv y' hy' hAI') hyW hy hmax hz hz1
    have hc := card_le hJ Z hv y hyW hy (isAlgebraic_of_map hJ Z hv y hyW hy hON) hW
    omega
  · rw [← heq]; exact hgs

theorem linearIndependent_of [Fact p.Prime] [CharP k p] (hJ : Y.IdealHull) (Z : Y.BaseHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) : Z.Independent := by
  obtain ⟨y, hyW, hy, hON⟩ := property_top hJ Z hv
  refine ⟨fun l => theta Z ⟨y l, mem_of_mem_subfield Y (hyW l)⟩, fun l => ⟨?_, isIntegral_eval Z _ (hy l)⟩,
    fun G I => le_of_monotone hJ Z hv y hyW hy hON G I⟩
  obtain ⟨r, a, g, ha, hyl⟩ := hyW l
  show theta Z _ ∈ _
  rw [isLinearMap_theta Z a (fun i => baseField_le_intermediateField L (ha i)) (fun i => (g i : K)) _ hyl]
  refine Submodule.sum_mem _ fun i _ => ?_
  have : a i • Z.H.ex ⟨(g i : K), trivial⟩ = (⟨a i, ha i⟩ : L.K') • Z.H.ex ⟨(g i : K), trivial⟩ := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem valuation_layer_induction {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    layerInduction k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hvι hfr hsj hbig hSJ hst E L Y hJ Z
  refine LayerInduction.linearIndependent_of hJ Z fun r hr => ?_
  obtain ⟨a, ha⟩ := hbig.onto r hr.le
  exact ⟨E.i a, L.le₁ a, by rw [E.iso, ha]⟩
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
