import Desingularization.SemistableReduction.PthRootSeries.SeparatingTranscendenceBasisAdjoin
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemRenaming

variable {k : Type u} [Field k] {p : ℕ}

lemma map_val_adjoin_eq_adjoinInitial {K : Type u} [Field K] [Algebra k K] {n j : ℕ} (t : Fin n → K)
    (M : IntermediateField k K) (hb : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, t m.1 ∈ M) :
    (IntermediateField.adjoin k (Set.range fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, hb m⟩ : M))).map M.val =
      AffinoidFrames.adjoinInitial k t j := by
  rw [IntermediateField.adjoin_map]
  unfold AffinoidFrames.adjoinInitial
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨m.1, m.2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩

theorem exists_isRadicialFreeSubst_isFiberSystem_restrictFiber (hSep : ExistsSeparatingBasisOfIntermediate k p) (hVC : VirtualCoordinatesAreUniversalPolydiscFibers k p) (hFiberSysExtInsep : FiberSystemExtendsAlongPurelyInseparable k p) {K P : Type u} [Field K]
    [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] (η : K →ₐ[k] P)
    (hfin : Algebra.EssFiniteType k K) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {n : ℕ} (t : Fin n → K) (ht : IsSeparatingTranscendenceBasis k t)
    {j : ℕ} (S : PowerSeriesModel p η t j) :
    ∃ (B : IntermediateField k S.M) (yM : Fin (n - j) → S.M) (Ψ₀ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
      (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (c : Fin (n - j) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P),
      (∀ h I, coeff I (Ψ₀ h) = coeff (Finsupp.mapDomain (finEquivVertical n j) I) (restrictToFrameVariables (j := j) (S.Φ h))) ∧
      B.map S.M.val = AffinoidFrames.adjoinInitial k t j ∧ IsSeparatingTranscendenceBasisOver B yM ∧ IsUniversalPolydiscFiber B yM (η.comp S.M.val) Ψ₀ ∧
      IsUniversalPolydiscFiber (AffinoidFrames.adjoinInitial k t j) (fun l => t (finEquivVertical n j l).1) η Ψ ∧ IsRadicialFreeSubst p c ∧
      ∀ h, Ψ (S.M.val h) = subst c (Ψ₀ h) := by
  obtain ⟨-, yV, hrel0, hrel⟩ := hSep K n j S.a t S.M S.base_mem ht hfin S.pow_mem
  obtain ⟨Ψv, hΨv, hfibv⟩ := (hVC S.M P n (η.comp S.M.val) S.Φ S.vc).2 j _ yV hrel0
    (fun m => S.base m)
  set B := IntermediateField.adjoin k (Set.range fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, S.base_mem m⟩ : S.M))
  have hmap : B.map S.M.val = AffinoidFrames.adjoinInitial k t j := map_val_adjoin_eq_adjoinInitial t S.M S.base_mem
  set e := finEquivVertical n j
  have hfib₀ : IsUniversalPolydiscFiber B (yV ∘ e) (η.comp S.M.val) (renameAlongEquiv e Ψv) := isFiberSystem_comp_renameAlongEquiv e hfibv
  have hrel₀ : IsSeparatingTranscendenceBasisOver B (yV ∘ e) := by
    refine ⟨hrel.1.comp e e.injective, fun g => ?_⟩
    have h := hrel.2 g
    rwa [← EquivLike.range_comp yV e] at h
  have hy' : IsSeparatingTranscendenceBasisOver (B.map S.M.val) (fun l => t (e l).1) := by
    rw [hmap]; exact isSeparatingTranscendenceBasisOver_adjoinInitial t ht j
  obtain ⟨Ψ, c, hΨ, hc, hΨc, -⟩ := hFiberSysExtInsep S.M K P S.M.val (n - j) S.a B (yV ∘ e)
    (fun l => t (e l).1) η (renameAlongEquiv e Ψv) hP hfin
    (by rw [IntermediateField.fieldRange_val]; exact S.pow_mem) hrel₀ hy' hfib₀
  refine ⟨B, yV ∘ e, renameAlongEquiv e Ψv, Ψ, c, fun h I => ?_, hmap, hrel₀, hfib₀, hmap ▸ hΨ, hc, hΨc⟩
  rw [coeff_renameAlongEquiv, hΨv]

end Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemRenaming
