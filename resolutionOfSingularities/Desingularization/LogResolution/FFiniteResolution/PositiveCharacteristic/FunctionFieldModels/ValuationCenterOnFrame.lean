import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RealValuationCenter
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mem_normalizedTube_support_eq_top_hasCenter {j : ℕ} (F : TorusVarietyWithBoundary k K j) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    (hdom : ∀ R ∈ W, ∃ R₀ ∈ F.X, Dominates R R₀) {R : Subalgebra k K} (hRW : R ∈ W)
    (hZ : (1 : K) ∉ pullback F.X F.π R) : ∃ w ∈ F.normalizedTube, w.R = ⊤ ∧ w.HasCenterOn R := by
  obtain ⟨R₀, hR₀, hd⟩ := hdom R hRW
  obtain ⟨S, hSf, hSR₀, ⟨f₀, hf₀S, hf₀⟩, hJ⟩ := exists_finite_spanIn_eq F.var F.idl hR₀
  have hSR : S ⊆ R := fun s hs => hd.1 (hSR₀ hs)
  have hSπ : ∀ s ∈ S, s ∈ F.π R₀ := fun s hs => by
    rw [hJ]
    exact Submodule.subset_span hs
  have hnu : ∀ s ∈ S, ¬ IsUnitIn R s := fun s hs hu => hZ (one_mem_spanIn_of_inv_mem
      (Submodule.subset_span ⟨R₀, hR₀, hd, hSπ s hs⟩) hu.2.1 hu.2.2)
  obtain ⟨A, hA, hRA, -⟩ := exists_isAffineChart_mem_spec hW hRW
  obtain ⟨v, hv, hvR⟩ := exists_isRealValuation_le_one ⟨A, hA, hRA⟩ ⟨hSR hf₀S, hnu f₀ hf₀S⟩ hf₀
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
  let w : SeminormPoint k K := pointOfRealValuationPow hv hk ht
  have hwR : w.R = ⊤ := rfl
  have hcR : w.HasCenterOn R := ⟨le_top, fun f hf => ⟨Real.rpow_le_one (hv.nonneg f) (hvR f hf).1 ht.le,
      (rpow_lt_one_iff_of_pos (hv.nonneg f) ht).trans (hvR f hf).2⟩⟩
  have hc₀ : w.HasCenterOn R₀ := hasCenter_of_dominates hcR hd
  have hXtop := top_mem_of_isNormalSeparatedVariety F.var
  have hone : (1 : K) ∈ F.π ⊤ := by
    obtain ⟨S', -, -, ⟨f', hf'S, hf'⟩, hJ'⟩ := exists_finite_spanIn_eq F.var F.idl hXtop
    rw [hJ']
    exact one_mem_spanIn_of_inv_mem (Submodule.subset_span hf'S) hf' trivial
  have hG : IsGreatest {t' | ∃ R' ∈ F.X, w.HasCenterOn R' ∧ ∃ f ∈ F.π R', t' = w.v f}
      (v s₀ ^ (-1 / Real.log (v s₀))) := by
    refine ⟨⟨R₀, hR₀, hc₀, s₀, hSπ s₀ hs₀, rfl⟩, ?_⟩
    rintro _ ⟨R', hR', hc', f, hf, rfl⟩
    have e := eq_of_hasCenter_of_support_eq_top F.var hwR hR' hR₀ hc' hc₀
    subst e
    rw [hJ] at hf
    exact Real.rpow_le_rpow (hv.nonneg f) (apply_le_of_mem_spanIn hv (fun r hr => (hvR r (hd.1 hr)).1) hM0.le
      (fun s hs => hmax s (hSf.mem_toFinset.2 hs)) f hf) ht.le
  refine ⟨w, ⟨⟨hXtop, hone, R₀, hR₀, hc₀⟩, ?_⟩, hwR, hcR⟩
  unfold idealNorm
  rw [hG.csSup_eq, hMt]

theorem existsValuationCentredOfDominatesFrame (k : Type u) [Field k] : ExistsValuationCentredOfDominatesFrame k :=
  fun _ _ _ _ F _ hW hdom _ hR hZ =>
    let ⟨w, hw, _, hc⟩ := exists_mem_normalizedTube_support_eq_top_hasCenter F hW hdom hR hZ
    ⟨w, hw, hc⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u
theorem existsValuationCentredOfDominatesFrame (k : Type u) [Field k] : ExistsValuationCentredOfDominatesFrame k := Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters.existsValuationCentredOfDominatesFrame k
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
