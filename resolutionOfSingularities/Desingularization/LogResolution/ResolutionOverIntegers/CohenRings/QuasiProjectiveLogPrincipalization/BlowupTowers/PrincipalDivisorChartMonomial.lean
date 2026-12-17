import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BoundaryMonoidGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusHypothesisPersistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.IdealNormOnUnitDisc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerTopIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ClosedRadiusBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SelfLiftOfZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SupNextLevelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PrincipalDivisorValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PrincipalDivisorPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialChartFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.MonomialDivisibility end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.MonomialDivisibility

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
universe u

namespace BoundaryGenerator
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.MonomialDivisibility
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryGenerator.spanIn_spanIn_singleton {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R R' : Subalgebra k K} (hle : R ≤ R')
    (f : K) : spanIn R' (spanIn R {f}) = spanIn R' {f} := by
  apply Set.Subset.antisymm
  · intro y hy
    unfold spanIn at hy ⊢
    refine Submodule.span_le.2 ?_ hy
    intro z hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    show (r : K) • f ∈ Submodule.span R' ({f} : Set K)
    have : (r : K) • f = (⟨r, hle r.2⟩ : R') • f := rfl
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · unfold spanIn
    exact Submodule.span_mono (Set.singleton_subset_iff.2 (Submodule.subset_span rfl))
end BoundaryGenerator

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltIdealNormBounds in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.principalDivisorIsFinite_of_chartMonomial_of_zariskiChartAt (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hCM : MonomialEqProdChartCoordMulUnit Λ p κ red s t φ)
    (hZ : ExistsZariskiChartAt Λ) : ExistsMonomialFactorWithNormAtCenter Λ p κ red s t φ := by
  intro K _ _ _ j F O _ _ _ Vp hOP hAC V I J D T If r₀ M L tw hL P hP hPr hG hs hsT hpi x hx hcx
  obtain ⟨i, rfl⟩ : ∃ i, L = i + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hPr hsT
  have hi : i < i + 1 := Nat.lt_succ_self i
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hOP.1
  have hB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hOP.1
  have hV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hOP.1
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hOP.1
  have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hOP.1 hFN
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hOP.1 hFN
  have hPt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hOP.1
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hUN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  obtain ⟨hw0, hIf, hInv, hgenX, hT⟩ := tw
  have hst : ∀ k < i + 1, ∀ R ∈ V (k + 1), ∃ R₀ ∈ V k, Dominates R R₀ := by
    intro k hk R hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := (hT k (by omega)).2.1.1 hR
    exact ⟨R₀, hR₀, hd⟩
  have hPc : ∀ k ≤ i + 1, ∃ R ∈ V k, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := WindowHypotheses.exists_isCenter_of_le_of_dominates hst P (i + 1) le_rfl hP.1.2.2.1
  have hPz : ∀ k ≤ i + 1, P ∈ boundaryPoints (Vp := Vp) (t := t) F (V k) := fun k hk =>
    ⟨⟨hP.1.1, hP.1.2.1, hPc k hk, hP.1.2.2.2⟩, hP.2⟩
  have hne : ∀ k ≤ i + 1, (V k).Nonempty := fun k hk => by
    obtain ⟨R, hR, -⟩ := hPc k hk; exact ⟨R, hR⟩
  have hov := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowHypotheses.liesOver_zero hst
  have hV0 : IsNormalVariety (V 0) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hw0 (hne 0 (Nat.zero_le _))
  have hTidl : IsCoherentIdeal (V 0) T := hw0.2.2.2.2.2.1.1
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.radiusHypothesisPersists_of_chartAxioms F (fun _ _ : UntiltPoint Vp Λ K t => False) (fun _ : PointSpace Λ K => True) hB hV hI hN hM
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeDescendsAllFrames_of_finiteNormalization Λ p κ red s t φ hFN hOP.1 K _ F hOP.2.2.1)
  have hEK : EquivarianceIsPreserved F (fun _ _ : UntiltPoint Vp Λ K t => False) (fun _ : PointSpace Λ K => True) :=
    fun _ _ _ _ _ _ _ _ _ => trivial
  have hW : ∀ k ≤ i + 1, WindowHypotheses (p := p) F (fun _ => True) (V k) (pullback (V 0) T) r₀ := by
    intro k
    induction k with
    | zero => intro _; exact WindowHypotheses.windowHypotheses_congr F (fun R hR => (hI.pull_self hV0 hTidl hR).symm) hw0
    | succ k ih =>
      intro hk
      have hwk := ih (by omega)
      have hVk : IsNormalVariety (V k) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hwk (hne k (by omega))
      have hts := hT k (by omega)
      have h := h1 hAC hEK (V k) (V (k + 1)) (pullback (V 0) T) (I k) r₀ hwk (Or.inl ⟨hts.1, hts.2.1⟩)
        hts.2.2.1 hts.2.2.2.1
      exact WindowHypotheses.windowHypotheses_congr F (fun R hR => hI.pull_pull hV0 hVk (hov k (by omega))
        (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowHypotheses.isLocalSubalgebra_of_isOpenSubspace hts.2.1 hR) (hst k (by omega) R hR)) h
  have hVar : ∀ k ≤ i + 1, IsNormalVariety (V k) := fun k hk => WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM (hW k hk) (hne k hk)
  have hopen : IsOpenSubspace F.X F.X := GaussPointExistence.isOpenSubspace_self F.var
  have hπq : F.IsAdmissibleIdeal F.X F.π := (hM.self F).2
  have hpowq : F.IsAdmissibleIdeal F.X (idealPow F.π M) := (hM.qops (hM.self F).1 hopen hπq hπq).2.2.1 M
  have hadd : IsCoherentIdeal F.X (idealAdd If (idealPow F.π M)) := (hI.ops hIf hpowq.1).2.1
  have hcos : IsCosupportedIn F.X (idealAdd If (idealPow F.π M)) F.π := by
    have h := (hI.ops_cos hopen hpowq.1 hIf hpowq.2.2).2.2.1
    intro R hR
    have h' := h R hR
    rwa [hI.pull_self F.var F.idl hR] at h'
  have hinvX : F.G.IsHomogeneousIdeal F.X (idealAdd If (idealPow F.π M)) := (hI.ops_inv hIf hInv hpowq.2.1).2.1
  have hVi := hW i (by omega)
  have hQ0 : F.IsAdmissibleIdeal (V i) (pullback F.X (idealAdd If (idealPow F.π M))) := by
    obtain ⟨Wm, -, hVW⟩ := hVi.1
    obtain ⟨a, b, c⟩ := hI.pull_idl F.var ⟨subset_rfl, hVW.2⟩ (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hVi) hadd
    exact ⟨a, c F.G F.inv hVi.2.2.1 hinvX, b F.π hcos⟩
  have hMemOwnClosedRadiusBall := memOwnClosedRadiusBall_of_existsChartLiftAtCenter (Vp := Vp) hOP.1 F hOP.2.1 hOP.2.2.1 (existsChartLiftAtCenter_of_existsZariskiChartAt hZ Vp F) (fun _ : PointSpace Λ K => True)
  have hUntiltNormPullback : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) T) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P :=
    WindowHypotheses.untiltIdealNorm_pullback hPt hV0 (hVar i (by omega)) (hov i (by omega)) hTidl P (hPc i (by omega))
  have ht0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P := WindowHypotheses.untiltIdealNorm_nonneg _ _ _
  have hg : IsCoherentIdeal (V 0) (pullback F.X If) := by
    obtain ⟨Wm, -, hVW⟩ := hw0.1
    exact (hI.pull_idl F.var ⟨subset_rfl, hVW.2⟩ (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0) hIf).1
  have hgle : ∀ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) Q ≤ 1 := TowerLevelBound.untiltIdealNorm_le_one hPt hV0 hg
  have hgX : ∀ Q : UntiltPoint Vp Λ K t, (∃ R ∈ V 0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X If Q := fun Q hc =>
    WindowHypotheses.untiltIdealNorm_pullback hPt F.var hV0 (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0) hIf Q hc
  have hsupT : ballSupNorm F (V i) (pullback (V 0) T) (pullback F.X (idealAdd If (idealPow F.π M))) P ≤
      max (supIdealNormOnBall F (V i) (V 0) (pullback F.X If) P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P) false) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ (r₀ * M)) := by
    unfold ballSupNorm
    apply Real.sSup_le _ (le_max_of_le_right (pow_nonneg ht0 _))
    rintro s ⟨Q₂, hQ2, rfl⟩
    obtain ⟨R, hR, hS, -, hmono⟩ :=
      closedRadiusBallSubsetUnitBall_of_frobeniusLiftBase hOP.1 hCM F (fun _ => True) hAC (V i) (pullback (V 0) T) r₀ hVi P (hPz i (by omega)) Q₂ hQ2
    obtain ⟨m, hmM, em⟩ := hVi.2.2.2.2.2.1.2.2 R hR
    obtain ⟨b, -, hbP, hbQ⟩ := hmono m hmM (hS.1.1 hmM.1) (hS.2.1.1 hmM.1)
    have eQ := UntiltFieldNorm.seminorm_eq_of_untiltFieldNorm_sub_lt hCy hUN _ hbQ
    have eP := UntiltFieldNorm.seminorm_eq_of_untiltFieldNorm_sub_lt hCy hUN _ hbP
    obtain ⟨hπQ, -⟩ := BallSupremumBound.untiltIdealNorm_boundaryIdeal_eq_pow_at_center F hPt hM hVi (hVar i (by omega)) hR hS.2.1 hmM.1 em
    obtain ⟨-, hTP⟩ := BallSupremumBound.untiltIdealNorm_boundaryIdeal_eq_pow_at_center F hPt hM hVi (hVar i (by omega)) hR hS.1 hmM.1 em
    have hcQ : ∃ R ∈ V i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q₂ R := ⟨R, hR, hS.2.1⟩
    rw [BallSupremumBound.untiltIdealNorm_pullback_idealAdd_idealPow F hPt (hVar i (by omega)) (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hVi) hIf hpowq.1 hadd hcQ, hπQ, eQ, ← eP,
      ← hTP, hUntiltNormPullback, ← pow_mul]
    apply max_le_max _ le_rfl
    have hc0 := WindowHypotheses.exists_isCenter_of_le_of_dominates hst Q₂ i (by omega) hcQ 0 (Nat.zero_le _)
    rw [← hgX Q₂ hc0]
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall
    apply le_csSup ⟨1, by rintro x ⟨Q, -, rfl⟩; exact hgle Q⟩
    rw [hUntiltNormPullback] at hQ2
    exact ⟨Q₂, hQ2, rfl⟩
  have hTs : ballSupNorm F (V i) (pullback (V 0) T) (pullback F.X (idealAdd If (idealPow F.π M))) P ≤
      supIdealNormOnBall F (V (i + 1)) (V 0) (pullback F.X If) P 1 true := hsupT.trans (max_le hsT hpi.le)
  have hWL := hW (i + 1) le_rfl
  obtain ⟨RX, hRX, hdX⟩ := WindowHypotheses.liesOver_space_of_windowHypotheses F hM hWL x hx
  obtain ⟨f, hfRX, hf0, hfgen⟩ := hgenX RX hRX
  have hxloc : IsLocalSubalgebra x := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowHypotheses.isLocalSubalgebra_of_isOpenSubspace (hT i hi).2.1 hx
  have hpullf : pullback F.X If x = spanIn x {f} := by
    rw [PullbackUnderDomination.pullback_eq_spanIn_of_dominates hV F.var subset_rfl hxloc hRX hdX, hfgen]
    exact BoundaryGenerator.spanIn_spanIn_singleton hdX.1 f
  have hfx : f ∈ x := hdX.1 hfRX
  have hsubX : ∀ R ∈ F.X, If R ⊆ R := SeparatedCenters.subset_of_isCoherentIdeal_of_chart_cover F.X If hIf hopen.2
  have hsepX : SeparatedCenters.IsSeparated F.X := SeparatedCenters.isSeparated_of_subset_isNormalVariety F.var subset_rfl
  have hgY : ∀ Y : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Y x → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) Y = Y.seminorm f := fun Y hY => by
    rw [hgX Y (WindowHypotheses.exists_isCenter_of_le_of_dominates hst Y (i + 1) le_rfl ⟨x, hx, hY⟩ 0 (Nat.zero_le _))]
    exact UntiltFieldNorm.untiltIdealNorm_eq_seminorm_generator hCy hsepX hsubX hRX hdX hY hpullf
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd0⟩ := (hT i hi).2.1.1 hx
  obtain ⟨h, hh⟩ := hPr x hx hcx
  have hJst := (hT i hi).2.2.2.2.2.1
  have hJeq := (hT i hi).2.2.2.2.2.2
  have hD : 0 < D i := (hT i hi).2.2.2.2.1
  obtain ⟨Wi, -, hVWi⟩ := hVi.1
  have hsubJ : ∀ R ∈ V i, J i R ⊆ R := SeparatedCenters.subset_of_isCoherentIdeal_of_chart_cover (V i) (J i) hJst.1 hVWi.2
  have hsepVi : SeparatedCenters.IsSeparated (V i) := SeparatedCenters.isSeparated_of_subset_isNormalVariety (hVar i (by omega)) subset_rfl
  have hhY : ∀ Y : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Y x → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (J i) Y = Y.seminorm h := fun Y hY =>
    UntiltFieldNorm.untiltIdealNorm_eq_seminorm_generator hCy hsepVi hsubJ hR0 hd0 hY hh
  have hhm : h ∈ boundaryMonoid (frameBoundaryIdeal F) x :=
    BoundaryGenerator.generator_mem_boundaryMonoid_of_pull_eq_spanIn F hCy (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hVi) hVWi.2 hJst.1 hJst.2.2.1 hR0 hd0 hcx hh
  have hhx : h ∈ x := hhm.1
  have hsubI0 : ∀ R ∈ V i, pullback F.X (idealAdd If (idealPow F.π M)) R ⊆ R := apply_subset_of_isCoherentIdeal (V i) _ hQ0.1 hVWi.2
  have hineq : ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F (V (i + 1)), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q x → Q.seminorm f ^ D i ≤ Q.seminorm h := by
    intro Q hQ hQx
    have hQi : Q ∈ boundaryPoints (Vp := Vp) (t := t) F (V i) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.mem_boundaryPoints_of_isOpenSubspace_normalizedBlowup F (hT i hi).2.1 hQ
    rw [← hhY Q hQx, hJeq Q hQi]
    apply pow_le_pow_left₀ (valuation_nonneg Q f)
    have e1 : Q.seminorm f = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X If Q := (UntiltFieldNorm.untiltIdealNorm_eq_seminorm_generator hCy hsepX hsubX hRX hdX hQx hpullf).symm
    have hcQi : ∃ R ∈ V i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R := ⟨R0, hR0, UntiltFieldNorm.isCenter_of_dominates hQx hd0⟩
    have e2 := BallSupremumBound.untiltIdealNorm_pullback_idealAdd_idealPow F hPt (hVar i (by omega)) (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hVi) hIf hpowq.1 hadd hcQi
    have h3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback F.X (idealAdd If (idealPow F.π M))) Q ≤
        ballSupNorm F (V i) (pullback (V 0) T) (pullback F.X (idealAdd If (idealPow F.π M))) Q := by
      unfold ballSupNorm
      exact le_csSup ⟨1, by rintro t ⟨Q', -, rfl⟩; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.untiltIdealNorm_le_one (V i) _ hsubI0 Q'⟩
        ⟨Q, hMemOwnClosedRadiusBall hAC (V i) (pullback (V 0) T) r₀ hVi Q hQi, rfl⟩
    rw [e1]
    exact (le_max_left _ _).trans (e2.symm.le.trans h3)
  obtain ⟨WL, hWLm, hVWL⟩ := hWL.1
  have hfD := principalDivisorValuation Λ p κ red s t φ K j F O Vp hOP hAC WL (V (i + 1)) hWLm hVWL x hx ⟨P, hP, hcx⟩ f h (D i) hD hfx hhx hhm.2.1 hineq
  obtain ⟨m, hm, f', hf'x, hfm, hmD⟩ := principalDivisorPullback_of_frobeniusLiftBase Λ hOP.1 K (frameBoundaryIdeal F) x (NormalizedBlowupCalculus.isChartPoint_of_mem hV (hVar (i + 1) le_rfl) hx)
    ((hT i hi).2.2.2.1 x hx).1 f h (D i) hD hfx hf0 hhm hfD
  have hs0 : 0 ≤ supIdealNormOnBall F (V (i + 1)) (V 0) (pullback F.X If) P 1 true := hs.le
  have hPm : P.seminorm m ≤ supIdealNormOnBall F (V (i + 1)) (V 0) (pullback F.X If) P 1 true := by
    obtain ⟨r, hr⟩ := SeparatedCenters.mem_spanIn_singleton.1 hmD
    have e : P.seminorm (m ^ D i) = P.seminorm (r : K) * P.seminorm h := by
      rw [← hr]; exact valuation_mul hCy P (hcx.1 r.2) (hcx.1 hhx)
    have epow : P.seminorm (m ^ D i) = P.seminorm m ^ D i := WindowHypotheses.toFun_pow (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm hCy P) (hcx.1 hm.1) (D i)
    have hPh : P.seminorm h = ballSupNorm F (V i) (pullback (V 0) T) (pullback F.X (idealAdd If (idealPow F.π M))) P ^ D i := by
      rw [← hhY P hcx]; exact hJeq P (hPz i (by omega))
    have hsT0 : 0 ≤ ballSupNorm F (V i) (pullback (V 0) T) (pullback F.X (idealAdd If (idealPow F.π M))) P :=
      Real.sSup_nonneg (by rintro t ⟨Q', -, rfl⟩; exact WindowHypotheses.untiltIdealNorm_nonneg _ _ _)
    have hle : P.seminorm m ^ D i ≤ supIdealNormOnBall F (V (i + 1)) (V 0) (pullback F.X If) P 1 true ^ D i := by
      rw [← epow, e, hPh]
      calc P.seminorm (r : K) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hcx.2 r r.2).1 (pow_nonneg hsT0 _)
        _ = _ := one_mul _
        _ ≤ _ := pow_le_pow_left₀ hsT0 hTs _
    exact le_of_pow_le_pow_left₀ (by omega) hs0 hle
  have hball : ∀ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V (i + 1)) (AlgHom.id Λ K) P Q
      (1 : ℝ).toNNReal true → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q x ∧ Q.seminorm m = P.seminorm m := by
    intro Q hQ
    obtain ⟨c, jj, jj', τ, τ', hjP, hjQ, hsc, hd⟩ := hQ
    have hd' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C jj jj' < 1 := by simpa using hd
    obtain ⟨R, hR, hS, -, hmono⟩ := inUnitBall_of_chartDistance_lt_one hOP.1 hCM hAC c hjP hjQ hsc hd'
    obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy (SeparatedCenters.isSeparated_of_subset_isNormalVariety (hVar (i + 1) le_rfl) subset_rfl) P hR hx hS.1 hcx
    obtain ⟨b, -, hbP, hbQ⟩ := hmono m hm (hS.1.1 hm.1) (hS.2.1.1 hm.1)
    exact ⟨hS.2.1, by rw [UntiltFieldNorm.seminorm_eq_of_untiltFieldNorm_sub_lt hCy hUN _ hbQ, UntiltFieldNorm.seminorm_eq_of_untiltFieldNorm_sub_lt hCy hUN _ hbP]⟩
  have hsm : supIdealNormOnBall F (V (i + 1)) (V 0) (pullback F.X If) P 1 true ≤ P.seminorm m := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth.supIdealNormOnBall
    apply Real.sSup_le _ (valuation_nonneg P m)
    rintro t ⟨Q, hQ, rfl⟩
    obtain ⟨hQx, hQm⟩ := hball Q hQ
    rw [hgY Q hQx, hfm, valuation_mul hCy Q (hQx.1 hm.1) (hQx.1 hf'x), hQm]
    exact mul_le_of_le_one_right (valuation_nonneg P m) (hQx.2 f' hf'x).1
  have hms : P.seminorm m = supIdealNormOnBall F (V (i + 1)) (V 0) (pullback F.X If) P 1 true := le_antisymm hPm hsm
  refine ⟨m, f', hm, hf'x, by rw [hpullf, hfm], ?_⟩
  intro Q hQ
  rcases hQ with hQP | hQ
  · subst hQP
    rw [hgY Q hcx, hfm, valuation_mul hCy Q (hcx.1 hm.1) (hcx.1 hf'x), hms]
  · obtain ⟨hQx, hQm⟩ := hball Q hQ
    rw [hgY Q hQx, hfm, valuation_mul hCy Q (hQx.1 hm.1) (hQx.1 hf'x), hQm, hms]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
