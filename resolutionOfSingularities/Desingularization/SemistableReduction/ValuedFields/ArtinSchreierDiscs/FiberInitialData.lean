import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RelativelySeparableModel
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableFiberModel

variable {k : Type u} [Field k] {p : ℕ}

lemma map_adjoin_algebraMap {K : Type u} [Field K] [Algebra k K] {n j : ℕ} (t : Fin n → K)
    (M : IntermediateField k K) (hb : ∀ m : basisSet n j, t m.1 ∈ M) :
    (IntermediateField.adjoin k (Set.range fun m : basisSet n j => (⟨t m.1, hb m⟩ : M))).map M.val =
      AffineSemistableModels.chartBasis k t j := by
  rw [IntermediateField.adjoin_map]
  unfold AffineSemistableModels.chartBasis
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨m.1, m.2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩

theorem exists_initial_data (hSep : SeparableIntermediate k p) (hVC : valuationCompatibleFiber k p) (hFibExtInsep : ExistsFibrationExtensionPurelyInseparable k p) {K P : Type u} [Field K]
    [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] (η : K →ₐ[k] P)
    (hfin : Algebra.EssFiniteType k K) (hP : LargeAction k P) {n : ℕ} (t : Fin n → K) (ht : IsSeparatingBasis k t)
    {j : ℕ} (S : ChartPredatum p η t j) :
    ∃ (B : IntermediateField k S.M) (yM : Fin (n - j) → S.M) (Ψ₀ : S.M →ₐ[k] series (n - j) P)
      (Ψ : K →ₐ[k] series (n - j) P) (c : Fin (n - j) → series (n - j) P),
      (∀ h I, coeff I (Ψ₀ h) = coeff (Finsupp.mapDomain (equiv n j) I) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ h))) ∧
      B.map S.M.val = AffineSemistableModels.chartBasis k t j ∧ IsRelativelySeparating B yM ∧ IsFibration B yM (η.comp S.M.val) Ψ₀ ∧
      IsFibration (AffineSemistableModels.chartBasis k t j) (fun l => t (equiv n j l).1) η Ψ ∧ IsRadical p c ∧
      ∀ h, Ψ (S.M.val h) = subst c (Ψ₀ h) := by
  obtain ⟨-, yV, hrel0, hrel⟩ := hSep K n j S.a t S.M S.base_mem ht hfin S.pow_mem
  obtain ⟨Ψv, hΨv, hfibv⟩ := (hVC S.M P n (η.comp S.M.val) S.Φ S.vc).2 j _ yV hrel0
    (fun m => S.base m)
  set B := IntermediateField.adjoin k (Set.range fun m : basisSet n j => (⟨t m.1, S.base_mem m⟩ : S.M))
  have hmap : B.map S.M.val = AffineSemistableModels.chartBasis k t j := map_adjoin_algebraMap t S.M S.base_mem
  set e := equiv n j
  have hfib₀ : IsFibration B (yV ∘ e) (η.comp S.M.val) (reindex e Ψv) := isFiber_reindex e hfibv
  have hrel₀ : IsRelativelySeparating B (yV ∘ e) := by
    refine ⟨hrel.1.comp e e.injective, fun g => ?_⟩
    have h := hrel.2 g
    rwa [← EquivLike.range_comp yV e] at h
  have hy' : IsRelativelySeparating (B.map S.M.val) (fun l => t (e l).1) := by
    rw [hmap]; exact relativelySeparable t ht j
  obtain ⟨Ψ, c, hΨ, hc, hΨc, -⟩ := hFibExtInsep S.M K P S.M.val (n - j) S.a B (yV ∘ e)
    (fun l => t (e l).1) η (reindex e Ψv) hP hfin
    (by rw [IntermediateField.fieldRange_val]; exact S.pow_mem) hrel₀ hy' hfib₀
  refine ⟨B, yV ∘ e, reindex e Ψv, Ψ, c, fun h I => ?_, hmap, hrel₀, hfib₀, hmap ▸ hΨ, hc, hΨc⟩
  rw [coeff_reindex, hΨv]

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableFiberModel
