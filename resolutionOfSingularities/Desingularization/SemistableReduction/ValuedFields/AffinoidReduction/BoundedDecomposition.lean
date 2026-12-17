import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.GaloisComparisonMap
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FiberInitialData
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FlatModelFrame
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.LayerOverField
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableFiberModel

variable {k : Type u} [Field k] {p : ℕ}

def baseSupport {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P] {ι : K →ₐ[k] P} {n j : ℕ}
    {t : Fin n → K} (S : ChartPredatum p ι t j) : ChartPredatum p ι t 0 where
  M := S.M
  a := S.a
  pow_mem := S.pow_mem
  base_mem := fun m => absurd m.2 (Nat.not_lt_zero _)
  Φ := S.Φ
  vc := S.vc
  base := fun m => absurd m.2 (Nat.not_lt_zero _)

lemma coeffSeq_zero {K : Type u} [Field K] [Algebra k K] {n : ℕ} (t : Fin n → K) : AffineSemistableModels.chartBasis k t 0 = ⊥ := by
  unfold AffineSemistableModels.chartBasis
  have hempty : t '' {m : Fin n | (m : ℕ) < 0} = ∅ := by
    ext x
    simp
  rw [hempty, IntermediateField.adjoin_empty]

theorem exists_isFibration_bounded_decomposition_zero (hSep : UniversalSplitting.SeparableIntermediate k p) (hVC : valuationCompatibleFiber k p) (hFibExtInsep : UniversalSplitting.ExistsFibrationExtensionPurelyInseparable k p) {K P : Type u} [Field K]
    [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] (η : K →ₐ[k] P)
    (hfin : Algebra.EssFiniteType k K) (hP : LargeAction k P) {n : ℕ} (t : Fin n → K) (ht : IsSeparatingBasis k t)
    (S : ChartPredatum p η t 0) :
    ∃ (Ψ₀ : S.M →ₐ[k] series (n - 0) P) (Ψ : K →ₐ[k] series (n - 0) P) (c : Fin (n - 0) → series (n - 0) P),
      (∀ h I, coeff I (Ψ₀ h) = coeff (Finsupp.mapDomain (equiv n 0) I) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := 0) (S.Φ h))) ∧
      IsFibration (AffineSemistableModels.chartBasis k t 0) (fun l => t (equiv n 0 l).1) η Ψ ∧ UniversalSplitting.IsRadical p c ∧
      (∀ h, Ψ (S.M.val h) = subst c (Ψ₀ h)) ∧
      ∀ g : series (n - 0) P, IsBounded g → ∃ (r : ℕ) (a : Fin r → series (n - 0) P) (h : Fin r → K),
        (∀ s, IsBounded (a s)) ∧ g = ∑ s, subst c (a s) * Ψ (h s) := by
  obtain ⟨-, yV, hrel0, hrel⟩ := hSep K n 0 S.a t S.M S.base_mem ht hfin S.pow_mem
  obtain ⟨Ψv, hΨv, hfibv⟩ := (hVC S.M P n (η.comp S.M.val) S.Φ S.vc).2 0 _ yV hrel0
    (fun m => S.base m)
  set B := IntermediateField.adjoin k (Set.range fun m : basisSet n 0 => (⟨t m.1, S.base_mem m⟩ : S.M))
  have hmap : B.map S.M.val = AffineSemistableModels.chartBasis k t 0 := map_adjoin_algebraMap t S.M S.base_mem
  set e := equiv n 0
  have hfib₀ : IsFibration B (yV ∘ e) (η.comp S.M.val) (reindex e Ψv) := isFiber_reindex e hfibv
  have hrel₀ : IsRelativelySeparating B (yV ∘ e) := by
    refine ⟨hrel.1.comp e e.injective, fun g => ?_⟩
    have h := hrel.2 g
    rwa [← EquivLike.range_comp yV e] at h
  have hy' : IsRelativelySeparating (B.map S.M.val) (fun l => t (e l).1) := by
    rw [hmap]
    exact relativelySeparable t ht 0
  obtain ⟨Ψ, c, hΨ, hc, hΨc, hlast⟩ := hFibExtInsep S.M K P S.M.val (n - 0) S.a B (yV ∘ e)
    (fun l => t (e l).1) η (reindex e Ψv) hP hfin
    (by rw [IntermediateField.fieldRange_val]; exact S.pow_mem) hrel₀ hy' hfib₀
  exact ⟨reindex e Ψv, Ψ, c, fun h I => by rw [coeff_reindex, hΨv], hmap ▸ hΨ, hc, hΨc, hlast⟩

theorem exists_isValuationCompatible_bounded_decomposition (hSep : UniversalSplitting.SeparableIntermediate k p) (hVC : valuationCompatibleFiber k p) (hFibExtInsep : UniversalSplitting.ExistsFibrationExtensionPurelyInseparable k p) (hFV : fiberVolume k p)
    (hD0 : AdditiveCurves.InitialDatum k p) {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] (v : Valuation K NNReal) (ι : K →ₐ[k] P) {n s : ℕ} (t : Fin n → K)
    (hv : ∀ g, ‖ι g‖ = v g) (hfr : Frame k p v t s) (hP : LargeAction k P) {j : ℕ} (S : ChartPredatum p ι t j) :
    ∃ (ΦL : K →ₐ[k] series n P) (c₀ : Fin n → series n P), IsValuationCompatible p ι ΦL ∧ UniversalSplitting.IsRadical p c₀ ∧
      (∀ h : S.M, ΦL h = subst c₀ (S.Φ h)) ∧
      ∀ g : series n P, IsBounded g → ∃ (r : ℕ) (a : Fin r → series n P) (h : Fin r → K),
        (∀ s, IsBounded (a s)) ∧ g = ∑ s, subst c₀ (a s) * ΦL (h s) := by
  obtain ⟨Ψ₀, Ψ, c, hcoef, hfib, hc, hΨc, hlast⟩ :=
    exists_isFibration_bounded_decomposition_zero hSep hVC hFibExtInsep ι hfr.vff.1 hP t hfr.sep (baseSupport S)
  have hΨ₀ : ∀ h, (Ψ₀ h : series n P) = S.Φ h := by
    intro h
    ext I
    rw [hcoef]
    show coeff (Finsupp.mapDomain Subtype.val (Finsupp.mapDomain (equiv n 0) I)) (S.Φ h) = _
    rw [← Finsupp.mapDomain_comp]
    have hid : (Subtype.val ∘ (equiv n 0)) = (id : Fin n → Fin n) :=
      funext fun l => Fin.ext (by simp [equiv])
    rw [hid, Finsupp.mapDomain_id]
  obtain ⟨Φ, hΦ⟩ := (hD0 K v hfr.vff hfr.thick n t hfr.sep P hP ι hv).1
  have hvc : IsValuationCompatible p ι Ψ :=
    (hFV K P (n - 0) (AffineSemistableModels.chartBasis k t 0) _ ι Ψ hP (relativelySeparable t hfr.sep 0) hfib).2.2.2 (coeffSeq_zero t) Φ hΦ
  refine ⟨Ψ, c, hvc, hc, fun h => ?_, hlast⟩
  have h2 := hΨ₀ h
  have h3 := hΨc h
  rw [← h2]
  exact h3

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries
