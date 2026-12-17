import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenter
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.SemistableReduction.SchemeModels.ValuationCenters
open Desingularization.SemistableReduction.BallPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mem_link_hasCenter_of_one_not_mem_pullback {j : ℕ} (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W)
    (hdom : ∀ R ∈ W, ∃ R₀ ∈ F.X, _root_.Desingularization.LogRegularModels.Dominates R R₀) {R : Subalgebra k K} (hRW : R ∈ W)
    (hZ : (1 : K) ∉ _root_.Desingularization.LogRegularModels.pullback F.X F.π R) : ∃ w ∈ F.link, w.R = ⊤ ∧ w.HasCenter R := by
  classical
  obtain ⟨R₀, hR₀X, hRR₀⟩ := hdom R hRW
  obtain ⟨S, hSfin, hSR₀, ⟨s₁, hs₁S, hs₁ne⟩, hπR₀⟩ := exists_finite_generators_of_mem F.var F.idl hR₀X
  have hS_mem : ∀ s ∈ S, s ∈ F.π R₀ := fun s hs => by
    rw [hπR₀]
    exact Submodule.subset_span hs
  have hSR : ∀ s ∈ S, s ∈ R := fun s hs => hRR₀.1 (hSR₀ hs)
  have hS_nonunit : ∀ s ∈ S, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R s := by
    intro s hs hu
    have hmem : s ∈ _root_.Desingularization.LogRegularModels.spanIn R
        {f | ∃ R' ∈ F.X, _root_.Desingularization.LogRegularModels.Dominates R R' ∧ f ∈ F.π R'} :=
      Submodule.subset_span ⟨R₀, hR₀X, hRR₀, hS_mem s hs⟩
    exact hZ (one_mem_spanIn_of_inv_mem hmem hu.2.1 hu.2.2)
  have hpt : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := by
    obtain ⟨A, hA, hRA, -⟩ := exists_chart_of_mem hW hRW
    exact ⟨A, hA, hRA⟩
  have hs₁nu : s₁ ∈ _root_.Desingularization.LogRegularModels.nonUnits R :=
    ⟨hSR s₁ hs₁S, hS_nonunit s₁ hs₁S⟩
  obtain ⟨v, hv, hvR⟩ := exists_realValuation_of_isPoint hpt hs₁nu hs₁ne
  have htriv : ∀ c : k, v (algebraMap k K c) ≤ 1 := fun c => (hvR _ (R.algebraMap_mem c)).1
  obtain ⟨s₀, hs₀S, hs₀max⟩ := Set.exists_max_image S v hSfin ⟨s₁, hs₁S⟩
  have hv₁pos : 0 < v s₁ :=
    lt_of_le_of_ne (hv.nonneg s₁) (fun h => hs₁ne ((hv.zero s₁).1 h.symm))
  have hMpos : 0 < v s₀ := lt_of_lt_of_le hv₁pos (hs₀max s₁ hs₁S)
  have hMlt : v s₀ < 1 := (hvR s₀ (hSR s₀ hs₀S)).2.mpr (hS_nonunit s₀ hs₀S)
  have hlog : Real.log (v s₀) < 0 := Real.log_neg hMpos hMlt
  have htpos : 0 < -1 / Real.log (v s₀) := div_pos_of_neg_of_neg (by norm_num) hlog
  have hMt : v s₀ ^ (-1 / Real.log (v s₀)) = Real.exp (-1) := by
    rw [Real.rpow_def_of_pos hMpos]
    congr 1
    field_simp [hlog.ne]
  let w : _root_.Desingularization.LogRegularModels.SeminormPoint k K :=
    pointOfRealValuationRpow hv htriv htpos
  have hwR : w.R = ⊤ := rfl
  have hwv : ∀ x, w.v x = v x ^ (-1 / Real.log (v s₀)) := fun x => rfl
  have hcen : w.HasCenter R := by
    refine ⟨fun x _ => (hwR ▸ Algebra.mem_top : x ∈ w.R), fun f hf => ?_⟩
    rw [hwv]
    obtain ⟨h1, h2⟩ := hvR f hf
    exact ⟨Real.rpow_le_one (hv.nonneg f) h1 htpos.le,
      (rpow_lt_one_iff_of_nonneg (hv.nonneg f) htpos).trans h2⟩
  have hcen₀ : w.HasCenter R₀ := center_of_dominates hcen hRR₀
  have htop : (⊤ : Subalgebra k K) ∈ F.X := top_mem_of_isNormalVariety F.var
  have hπtop : (1 : K) ∈ F.π ⊤ := by
    obtain ⟨T, -, -, ⟨f, hfT, hf0⟩, hT⟩ := exists_finite_generators_of_mem F.var F.idl htop
    rw [hT]
    exact one_mem_spanIn_of_inv_mem (Submodule.subset_span hfT) hf0 Algebra.mem_top
  have hset : {x | ∃ R' ∈ F.X, w.HasCenter R' ∧ ∃ f ∈ F.π R', x = w.v f} =
      (fun f => v f ^ (-1 / Real.log (v s₀))) '' F.π R₀ := by
    ext x
    constructor
    · rintro ⟨R', hR'X, hR'c, f, hf, rfl⟩
      have hR' : R' = R₀ := center_unique F.var hwR hR'X hR₀X hR'c hcen₀
      rw [hR'] at hf
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨R₀, hR₀X, hcen₀, f, hf, rfl⟩
  have hnorm : _root_.Desingularization.LogRegularModels.idealNorm F.X F.π w = Real.exp (-1) := by
    unfold _root_.Desingularization.LogRegularModels.idealNorm
    rw [hset, ← hMt]
    apply IsGreatest.csSup_eq
    refine ⟨⟨s₀, hS_mem s₀ hs₀S, rfl⟩, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hle : v f ≤ v s₀ := by
      rw [hπR₀] at hf
      exact le_of_mem_spanIn_of_le hv (fun r hr => (hvR r (hRR₀.1 hr)).1) (hv.nonneg s₀) hs₀max f hf
    exact Real.rpow_le_rpow (hv.nonneg f) hle htpos.le
  exact ⟨w, ⟨⟨htop, hπtop, R₀, hR₀X, hcen₀⟩, hnorm⟩, hwR, hcen⟩

theorem existsValuationCenter (k : Type u) [Field k] : Desingularization.SemistableReduction.SchemeModels.ExistsValuationCenter k := by
  unfold Desingularization.SemistableReduction.SchemeModels.ExistsValuationCenter
  intro K _ _ j F W hW hdom R hRW hZ
  obtain ⟨w, hw, -, hc⟩ := exists_mem_link_hasCenter_of_one_not_mem_pullback F hW hdom hRW hZ
  exact ⟨w, hw, hc⟩
end Desingularization.SemistableReduction.SchemeModels.ValuationCenters

namespace Desingularization.SemistableReduction.SchemeModels
universe u
theorem existsValuationCenter (k : Type u) [Field k] : Desingularization.SemistableReduction.SchemeModels.ExistsValuationCenter k := by
  exact Desingularization.SemistableReduction.SchemeModels.ValuationCenters.existsValuationCenter k
end Desingularization.SemistableReduction.SchemeModels
