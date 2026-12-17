import Foliation.Compat.Regularity.RealValuationCenter
namespace Foliation.Compat.Regularity
open Desingularization.LogRegularModels Torification
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_point_R_eq_top_hasCenter_of_one_not_mem_pullback {j : ℕ} (F : TorusInvariantPair k K j) {W : Model k K} (hW : IsNormalVariety W)
    (hdom : ∀ R ∈ W, ∃ R₀ ∈ F.X, Dominates R R₀) {R : Subalgebra k K} (hRW : R ∈ W)
    (hZ : (1 : K) ∉ pullback F.X F.π R) : ∃ w ∈ F.link, w.R = ⊤ ∧ w.HasCenter R := by
  obtain ⟨R₀, hR₀, hd⟩ := hdom R hRW
  obtain ⟨S, hSf, hSR₀, ⟨f₀, hf₀S, hf₀⟩, hJ⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_finite_generators_of_mem F.var F.idl hR₀
  have hSR : S ⊆ R := fun s hs => hd.1 (hSR₀ hs)
  have hSπ : ∀ s ∈ S, s ∈ F.π R₀ := fun s hs => by
    rw [hJ]
    exact Submodule.subset_span hs
  have hnu : ∀ s ∈ S, ¬ IsUnitIn R s := fun s hs hu => hZ (one_mem_spanIn_of_inv_mem
      (Submodule.subset_span ⟨R₀, hR₀, hd, hSπ s hs⟩) hu.2.1 hu.2.2)
  obtain ⟨A, hA, hRA, -⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_chart_of_mem hW hRW
  obtain ⟨v, hv, hvR⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_realValuation_of_isPoint ⟨A, hA, hRA⟩ ⟨hSR hf₀S, hnu f₀ hf₀S⟩ hf₀
  obtain ⟨s₀, hs₀, hmax⟩ := hSf.toFinset.exists_max_image v ⟨f₀, hSf.mem_toFinset.2 hf₀S⟩
  rw [Set.Finite.mem_toFinset] at hs₀
  have hM0 : 0 < v s₀ :=
    lt_of_lt_of_le ((hv.nonneg f₀).lt_of_ne fun e => hf₀ ((hv.zero f₀).1 e.symm))
      (hmax f₀ (hSf.mem_toFinset.2 hf₀S))
  have hM1 : v s₀ < 1 := ((hvR s₀ (hSR hs₀)).2).2 (hnu s₀ hs₀)
  have hlog : Real.log (v s₀) < 0 := Real.log_neg hM0 hM1
  have ht : 0 < -1 / Real.log (v s₀) := div_pos_of_neg_of_neg (by norm_num) hlog
  have hMt : v s₀ ^ (-1 / Real.log (v s₀)) = Real.exp (-1) := by
    rw [Real.rpow_def_of_pos hM0]
    congr 1
    field_simp [hlog.ne]
  have hk : ∀ c : k, v (algebraMap k K c) ≤ 1 := fun c => (hvR _ (R.algebraMap_mem c)).1
  let w : Desingularization.LogRegularModels.SeminormPoint k K := pointOfRealValuationRpow hv hk ht
  have hwR : w.R = ⊤ := rfl
  have hcR : w.HasCenter R := ⟨le_top, fun f hf => ⟨Real.rpow_le_one (hv.nonneg f) (hvR f hf).1 ht.le,
      (rpow_lt_one_iff_of_nonneg (hv.nonneg f) ht).trans (hvR f hf).2⟩⟩
  have hc₀ : w.HasCenter R₀ := hasCenter_of_dominates hcR hd
  have hXtop := top_mem_of_isNormalVariety F.var
  have hone : (1 : K) ∈ F.π ⊤ := by
    obtain ⟨S', -, -, ⟨f', hf'S, hf'⟩, hJ'⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_finite_generators_of_mem F.var F.idl hXtop
    rw [hJ']
    exact one_mem_spanIn_of_inv_mem (Submodule.subset_span hf'S) hf' trivial
  have hG : IsGreatest {t' | ∃ R' ∈ F.X, w.HasCenter R' ∧ ∃ f ∈ F.π R', t' = w.v f}
      (v s₀ ^ (-1 / Real.log (v s₀))) := by
    refine ⟨⟨R₀, hR₀, hc₀, s₀, hSπ s₀ hs₀, rfl⟩, ?_⟩
    rintro _ ⟨R', hR', hc', f, hf, rfl⟩
    have e := eq_of_hasCenter_of_mem_variety F.var hwR hR' hR₀ hc' hc₀
    subst e
    rw [hJ] at hf
    exact Real.rpow_le_rpow (hv.nonneg f)
      (realValuation_le_of_mem_spanIn hv (fun r hr => (hvR r (hd.1 hr)).1) hM0.le
        (fun s hs => hmax s (hSf.mem_toFinset.2 hs)) f hf) ht.le
  refine ⟨w, ⟨⟨hXtop, hone, R₀, hR₀, hc₀⟩, ?_⟩, hwR, hcR⟩
  unfold Desingularization.LogRegularModels.idealNorm
  rw [hG.csSup_eq, hMt]

theorem existsValuationCenter' (k : Type u) [Field k] : ValuationCentresExist k :=
  fun _ _ _ _ F _ hW hdom _ hR hZ =>
    let ⟨w, hw, _, hc⟩ := exists_point_R_eq_top_hasCenter_of_one_not_mem_pullback F hW hdom hR hZ
    ⟨w, hw, hc⟩
end Foliation.Compat.Regularity

namespace Foliation.Compat.Regularity
universe u
theorem existsValuationCenter (k : Type u) [Field k] : ValuationCentresExist k := Foliation.Compat.Regularity.existsValuationCenter' k
end Foliation.Compat.Regularity
