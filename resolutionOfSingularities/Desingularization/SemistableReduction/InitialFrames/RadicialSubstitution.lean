import Desingularization.SemistableReduction.InitialFrames.FrobeniusRoot
import Desingularization.SemistableReduction.PthRootSeries.RadicialFreeFiberSystems
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinateDefs
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.FlatCoordinateSystems
import Desingularization.SemistableReduction.OrthonormalFrames.LayerFieldData
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemRenaming

variable {k : Type u} [Field k] {p : ℕ}

def toLevelZero {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P] {ι : K →ₐ[k] P} {n j : ℕ}
    {t : Fin n → K} (S : PowerSeriesModel p ι t j) : PowerSeriesModel p ι t 0 where
  M := S.M
  a := S.a
  pow_mem := S.pow_mem
  base_mem := fun m => absurd m.2 (Nat.not_lt_zero _)
  Φ := S.Φ
  vc := S.vc
  base := fun m => absurd m.2 (Nat.not_lt_zero _)

lemma adjoinInitial_zero {K : Type u} [Field K] [Algebra k K] {n : ℕ} (t : Fin n → K) : AffinoidFrames.adjoinInitial k t 0 = ⊥ := by
  unfold AffinoidFrames.adjoinInitial
  have : t '' {m : Fin n | (m : ℕ) < 0} = ∅ := by
    ext x; simp
  rw [this, IntermediateField.adjoin_empty]

theorem exists_radicial_fiberSystem_adjoinInitial_zero (hSep : ArtinSchreierDiscs.ExistsSeparatingBasisOfIntermediate k p) (hVC : VirtualCoordinatesAreUniversalPolydiscFibers k p) (hFiberExtendsInsep : ArtinSchreierDiscs.FiberSystemExtendsAlongPurelyInseparable k p) {K P : Type u} [Field K]
    [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] (η : K →ₐ[k] P)
    (hfin : Algebra.EssFiniteType k K) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {n : ℕ} (t : Fin n → K) (ht : IsSeparatingTranscendenceBasis k t)
    (S : PowerSeriesModel p η t 0) :
    ∃ (Ψ₀ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P) (c : Fin (n - 0) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P),
      (∀ h I, coeff I (Ψ₀ h) = coeff (Finsupp.mapDomain (finEquivVertical n 0) I) (restrictToFrameVariables (j := 0) (S.Φ h))) ∧
      IsUniversalPolydiscFiber (AffinoidFrames.adjoinInitial k t 0) (fun l => t (finEquivVertical n 0 l).1) η Ψ ∧ ArtinSchreierDiscs.IsRadicialFreeSubst p c ∧
      (∀ h, Ψ (S.M.val h) = subst c (Ψ₀ h)) ∧
      ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ (r : ℕ) (a : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P) (h : Fin r → K),
        (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a s)) ∧ g = ∑ s, subst c (a s) * Ψ (h s) := by
  obtain ⟨-, yV, hrel0, hrel⟩ := hSep K n 0 S.a t S.M S.base_mem ht hfin S.pow_mem
  obtain ⟨Ψv, hΨv, hfibv⟩ := (hVC S.M P n (η.comp S.M.val) S.Φ S.vc).2 0 _ yV hrel0
    (fun m => S.base m)
  set B := IntermediateField.adjoin k (Set.range fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n 0 => (⟨t m.1, S.base_mem m⟩ : S.M))
  have hmap : B.map S.M.val = AffinoidFrames.adjoinInitial k t 0 := map_val_adjoin_eq_adjoinInitial t S.M S.base_mem
  set e := finEquivVertical n 0
  have hfib₀ : IsUniversalPolydiscFiber B (yV ∘ e) (η.comp S.M.val) (renameAlongEquiv e Ψv) := isFiberSystem_comp_renameAlongEquiv e hfibv
  have hrel₀ : IsSeparatingTranscendenceBasisOver B (yV ∘ e) := by
    refine ⟨hrel.1.comp e e.injective, fun g => ?_⟩
    have h := hrel.2 g
    rwa [← EquivLike.range_comp yV e] at h
  have hy' : IsSeparatingTranscendenceBasisOver (B.map S.M.val) (fun l => t (e l).1) := by
    rw [hmap]; exact isSeparatingTranscendenceBasisOver_adjoinInitial t ht 0
  obtain ⟨Ψ, c, hΨ, hc, hΨc, hlast⟩ := hFiberExtendsInsep S.M K P S.M.val (n - 0) S.a B (yV ∘ e)
    (fun l => t (e l).1) η (renameAlongEquiv e Ψv) hP hfin
    (by rw [IntermediateField.fieldRange_val]; exact S.pow_mem) hrel₀ hy' hfib₀
  exact ⟨renameAlongEquiv e Ψv, Ψ, c, fun h I => by rw [coeff_renameAlongEquiv, hΨv], hmap ▸ hΨ, hc, hΨc, hlast⟩

theorem exists_radicialSubst_extending_powerSeriesModel (hSep : ArtinSchreierDiscs.ExistsSeparatingBasisOfIntermediate k p) (hVC : VirtualCoordinatesAreUniversalPolydiscFibers k p) (hFiberExtendsInsep : ArtinSchreierDiscs.FiberSystemExtendsAlongPurelyInseparable k p) (hFV : UniversalPolydiscFiberBaseChangeAndVolume k p)
    (hD0 : AlgClosedValuedFields.ExistsVirtualCoordinates k p) {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] (v : Valuation K NNReal) (ι : K →ₐ[k] P) {n s : ℕ} (t : Fin n → K)
    (hv : ∀ g, ‖ι g‖ = v g) (hfr : StateFrame k p v t s) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {j : ℕ} (S : PowerSeriesModel p ι t j) :
    ∃ (ΦL : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (c₀ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P), Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ι ΦL ∧ ArtinSchreierDiscs.IsRadicialFreeSubst p c₀ ∧
      (∀ h : S.M, ΦL h = subst c₀ (S.Φ h)) ∧
      ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ (r : ℕ) (a : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (h : Fin r → K),
        (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a s)) ∧ g = ∑ s, subst c₀ (a s) * ΦL (h s) := by
  obtain ⟨Ψ₀, Ψ, c, hcoef, hfib, hc, hΨc, hlast⟩ :=
    exists_radicial_fiberSystem_adjoinInitial_zero hSep hVC hFiberExtendsInsep ι hfr.vff.1 hP t hfr.sep (toLevelZero S)
  have hΨ₀ : ∀ h, (Ψ₀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = S.Φ h := by
    intro h
    ext I
    rw [hcoef]
    show coeff (Finsupp.mapDomain Subtype.val (Finsupp.mapDomain (finEquivVertical n 0) I)) (S.Φ h) = _
    rw [← Finsupp.mapDomain_comp]
    have : (Subtype.val ∘ (finEquivVertical n 0)) = (id : Fin n → Fin n) := funext fun l => Fin.ext (by simp [finEquivVertical])
    rw [this, Finsupp.mapDomain_id]
  obtain ⟨Φ, hΦ⟩ := (hD0 K v hfr.vff hfr.thick n t hfr.sep P hP ι hv).1
  have hvc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ι Ψ :=
    (hFV K P (n - 0) (AffinoidFrames.adjoinInitial k t 0) _ ι Ψ hP (isSeparatingTranscendenceBasisOver_adjoinInitial t hfr.sep 0) hfib).2.2.2 (adjoinInitial_zero t) Φ hΦ
  refine ⟨Ψ, c, hvc, hc, fun h => ?_, hlast⟩
  have h2 := hΨ₀ h
  have := hΨc h
  rw [← h2]; exact this

end Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
