import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.IdealNormOnUnitDisc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupTowerExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.NormConstancyOnUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TowerLength
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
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
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltIdealNormOnTower end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltIdealNormOnTower

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace TowerLevelBound
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltIdealNormOnTower
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {om : UntiltPointRel Vp Λ K tb} {eqv : PointSpace Λ K → Prop}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLevelBound.untiltIdealNorm_le_one (hP : ValuativePointProperties Λ) {W : PointSpace Λ K} {J : IdealSheaf Λ K} (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J)
    (Q : UntiltPoint Vp Λ K tb) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J Q ≤ 1 := by
  by_cases hc : ∃ R ∈ W, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R
  · exact WindowHypotheses.untiltIdealNorm_le_one_of_isCenter hP hW hJ Q hc
  · have : {t | ∃ R ∈ W, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R ∧ ∃ f ∈ J R, t = Q.seminorm f} = ∅ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R, hR, hcR, -⟩; exact hc ⟨R, hR, hcR⟩
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm; rw [this, Real.sSup_empty]; exact zero_le_one

end
end TowerLevelBound

namespace TowerLevelBound
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltIdealNormOnTower
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {om : UntiltPointRel Vp Λ K tb} {eqv : PointSpace Λ K → Prop}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLevelBound.ballSupNorm_le_untiltIdealNorm_of_isTowerLevel (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) (hP : ValuativePointProperties Λ) (h1 : RadiusHypothesisPersists F om eqv) (h3 : SchwarzBoundForTowerLevel F om eqv)
    (hAC : MonicPolynomialsHaveRoots Vp) (hEK : EquivarianceIsPreserved F om eqv) {V : ℕ → PointSpace Λ K} {I J : ℕ → IdealSheaf Λ K} {D : ℕ → ℕ}
    {T I₀ : IdealSheaf Λ K} {r₀ M L : ℕ} (hw0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.WindowHypotheses (p := p) F eqv (V 0) T r₀) (hq0 : F.IsAdmissibleIdeal (V 0) I₀)
    (hM0 : ∀ P ∈ boundaryPoints (Vp := Vp) (t := tb) F (V 0), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P ^ M ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P) (hL : r₀ * M + 1 ≤ L + 1)
    (hT : ∀ i < L + 1, IsTowerLevel F om (V i) (V (i + 1)) (pullback (V 0) T) (pullback (V 0) I₀) (I i) (J i) (D i))
    (hpr : ∀ i < L + 1, ∀ R ∈ V (i + 1), IsPrincipalAt (pullback (V i) (J i)) R)
    (P : UntiltPoint Vp Λ K tb) (hPL : P ∈ boundaryPoints (Vp := Vp) (t := tb) F (V (L + 1))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm F (V L) (pullback (V 0) T) (pullback (V 0) I₀) P ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P := by
  have hst : ∀ i < L + 1, ∀ R ∈ V (i + 1), ∃ R₀ ∈ V i, Dominates R R₀ := by
    intro i hi R hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := (hT i hi).2.1.1 hR
    exact ⟨R₀, hR₀, hd⟩
  have hPc : ∀ i ≤ L + 1, ∃ R ∈ V i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := WindowHypotheses.exists_isCenter_of_le_of_dominates hst P (L + 1) le_rfl hPL.1.2.2.1
  have hPz : ∀ i ≤ L + 1, P ∈ boundaryPoints (Vp := Vp) (t := tb) F (V i) := fun i hi =>
    ⟨⟨hPL.1.1, hPL.1.2.1, hPc i hi, hPL.1.2.2.2⟩, hPL.2⟩
  have hne : ∀ i ≤ L + 1, (V i).Nonempty := fun i hi => by
    obtain ⟨R, hR, -⟩ := hPc i hi; exact ⟨R, hR⟩
  have hov := WindowHypotheses.liesOver_zero hst
  have hV0 : IsNormalVariety (V 0) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hw0 (hne 0 (Nat.zero_le _))
  have hTidl : IsCoherentIdeal (V 0) T := hw0.2.2.2.2.2.1.1
  have hW : ∀ i ≤ L + 1, _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.WindowHypotheses (p := p) F eqv (V i) (pullback (V 0) T) r₀ := by
    intro i
    induction i with
    | zero => intro _; exact WindowHypotheses.windowHypotheses_congr F (fun R hR => (hI.pull_self hV0 hTidl hR).symm) hw0
    | succ i ih =>
      intro hi
      have hwi := ih (by omega)
      have hVi : IsNormalVariety (V i) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hwi (hne i (by omega))
      have hts := hT i (by omega)
      have h := h1 hAC hEK (V i) (V (i + 1)) (pullback (V 0) T) (I i) r₀ hwi (Or.inl ⟨hts.1, hts.2.1⟩)
        hts.2.2.1 hts.2.2.2.1
      exact WindowHypotheses.windowHypotheses_congr F (fun R hR => hI.pull_pull hV0 hVi (hov i (by omega))
        (WindowHypotheses.isLocalSubalgebra_of_isOpenSubspace hts.2.1 hR) (hst i (by omega) R hR)) h
  have hVar : ∀ i ≤ L + 1, IsNormalVariety (V i) := fun i hi => WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM (hW i hi) (hne i hi)
  have hQi : ∀ i ≤ L + 1, F.IsAdmissibleIdeal (V i) (pullback (V 0) I₀) := by
    intro i hi
    have hwi := hW i hi
    obtain ⟨Wm, -, hVW⟩ := hwi.1
    have hoo : IsOpenSubspace (V i) (V i) := ⟨subset_rfl, hVW.2⟩
    obtain ⟨a, b, c⟩ := hI.pull_idl hV0 hoo (hov i hi) hq0.1
    refine ⟨a, c F.G hw0.2.2.1 hwi.2.2.1 hq0.2.1, ?_⟩
    intro R hR
    have e := hI.pull_pull (J := F.π) F.var hV0 (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0) (WindowHypotheses.isLocalSubalgebra_of_isOpenSubspace hVW hR) (hov i hi R hR)
    rw [← e]; exact b _ hq0.2.2 R hR
  have hN : ∀ i ≤ L + 1, ∀ Q' : UntiltPoint Vp Λ K tb, (∃ R ∈ V i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q' R) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) I₀) Q' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ Q' := fun i hi Q' hc =>
    WindowHypotheses.untiltIdealNorm_pullback hP hV0 (hVar i hi) (hov i hi) hq0.1 Q' hc
  have hUntiltNormPullback : ∀ i ≤ L + 1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) T) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P := fun i hi =>
    WindowHypotheses.untiltIdealNorm_pullback hP hV0 (hVar i hi) (hov i hi) hTidl P (hPc i hi)
  obtain ⟨R₀, hR₀, hc₀⟩ := hPc 0 (Nat.zero_le _)
  have hO : P.LiesOver (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P) := ⟨rfl, fun _ => rfl⟩
  have wc := (GaussPoint.isCenter_iff_isCenteredAt hO).1 hc₀
  obtain ⟨m, hmM, em⟩ := hw0.2.2.2.2.2.1.2.2 R₀ hR₀
  have hπ := hw0.2.2.2.2.2.2.1 R₀ hR₀ m em
  have hmR : m ∈ R₀ := hmM.1
  have ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P = (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P).v m := by
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hO]
    obtain ⟨⟨g, hg, e⟩, -⟩ := hP.norm hV0 hR₀ wc (Set.finite_singleton m) (Set.singleton_nonempty m)
      (Set.singleton_subset_iff.2 hmR) em
    rw [Set.mem_singleton_iff.1 hg] at e; exact e
  have htπ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P = (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P).v m ^ r₀ := by
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hO, ← hP.norm_pull F.var hV0 (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0) F.idl ⟨R₀, hR₀, wc⟩]
    obtain ⟨⟨g, hg, e⟩, -⟩ := hP.norm hV0 hR₀ wc (Set.finite_singleton (m ^ r₀)) (Set.singleton_nonempty _)
      (Set.singleton_subset_iff.2 (pow_mem hmR r₀)) hπ
    rw [Set.mem_singleton_iff.1 hg] at e; rw [e]; exact WindowHypotheses.toFun_pow _ (wc.1 hmR) r₀
  have ht0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P := WindowHypotheses.untiltIdealNorm_nonneg _ _ _
  have ht1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ≤ 1 := by rw [ht]; exact (wc.2 m hmR).1
  have htpow : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ r₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by rw [ht, htπ]
  have h3i := fun i (hi : i < L + 1) => h3 hAC (V i) (V (i + 1)) (pullback (V 0) T) (pullback (V 0) I₀) (I i) (J i) r₀
    (D i) (hW i (by omega)) (hQi i (by omega)) (hT i hi) P (hPz (i + 1) (by omega))
    (fun R hR _ => hpr i hi R hR)
  have hb : ∀ i < L + 1, _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm F (V i) (pullback (V 0) T) (pullback (V 0) I₀) P ≤ max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P * sSup {x | ∃ Q', _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (frameBoundaryIdeal F) (V i) P Q' ∧ x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) I₀) Q'}) := by
    intro i hi
    have h := (h3i i hi).2
    rwa [hN i (by omega) P (hPc i (by omega)), hUntiltNormPullback i (by omega)] at h
  have hbn : ∀ i, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm F (V i) (pullback (V 0) T) (pullback (V 0) I₀) P := by
    intro i; unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm; apply Real.sSup_nonneg; rintro x ⟨Q', -, rfl⟩; exact WindowHypotheses.untiltIdealNorm_nonneg _ _ _
  have hs0 : sSup {x | ∃ Q', _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (frameBoundaryIdeal F) (V 0) P Q' ∧ x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback (V 0) I₀) Q'} ≤ 1 := by
    apply Real.sSup_le _ zero_le_one
    rintro x ⟨Q', ⟨R, hR, hS, -⟩, rfl⟩
    rw [hN 0 (Nat.zero_le _) Q' ⟨R, hR, hS.2.1⟩]
    exact WindowHypotheses.untiltIdealNorm_le_one_of_isCenter hP hV0 hq0.1 Q' ⟨R, hR, hS.2.1⟩
  have hs : ∀ i, i + 1 < L + 1 → sSup {x | ∃ Q', _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (frameBoundaryIdeal F) (V (i + 1)) P Q' ∧
      x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V (i + 1)) (pullback (V 0) I₀) Q'} ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm F (V i) (pullback (V 0) T) (pullback (V 0) I₀) P := by
    intro i hi
    apply Real.sSup_le _ (hbn i)
    rintro x ⟨Q', hQ', rfl⟩
    obtain ⟨R, hR, hS, -⟩ := id hQ'
    have hc := WindowHypotheses.exists_isCenter_of_le_of_dominates hst Q' (i + 1) (by omega) ⟨R, hR, hS.2.1⟩
    rw [hN (i + 1) (by omega) Q' (hc (i + 1) le_rfl), ← hN i (by omega) Q' (hc i (by omega))]
    exact (h3i i (by omega)).1 Q' hQ'
  have hrec := WindowHypotheses.le_max_pow_of_le_max_mul (a := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P) (t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P)
    (s := fun i => sSup {x | ∃ Q', _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (frameBoundaryIdeal F) (V i) P Q' ∧ x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) I₀) Q'})
    (b := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm F (V i) (pullback (V 0) T) (pullback (V 0) I₀) P) (L := L + 1)
    (WindowHypotheses.untiltIdealNorm_nonneg _ _ _) ht0 ht1 hs0 hb hs
  have hfin := hrec L (by omega)
  have htL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ (L + 1) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P :=
    calc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ (L + 1) ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ (r₀ * M) := pow_le_pow_of_le_one ht0 ht1 (by omega)
      _ = (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ r₀) ^ M := pow_mul _ _ _
      _ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P ^ M := by rw [htpow]
      _ ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P := hM0 P (hPz 0 (Nat.zero_le _))
  exact hfin.trans (max_le le_rfl htL)

end
end TowerLevelBound

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K tb) (eqv : PointSpace Λ K → Prop)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.towerTopIdealSinglyGenerated (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) (hP : ValuativePointProperties Λ) {κ : Type u} [Field κ] [CharP κ p]
    (hOf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.SeminormPointLiftsToUntiltPoint Λ tb κ p) (hPR : PrincipalOfNormPowEqMonomial Λ)
    (h1 : RadiusHypothesisPersists F om eqv) (h3 : SchwarzBoundForTowerLevel F om eqv) (hsb : MemOwnClosedRadiusBall (Vp := Vp) tb F eqv) (hp : F.p = p)
    (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F tb) : PrincipalAtTowerTop F om eqv κ := by
  intro hAC hBoundedSeminormsArePullbacks hEK V I J D T I₀ r₀ M L hw0 hq0 hM0 hL hT hpr R hRL
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hst : ∀ i < L + 1, ∀ R ∈ V (i + 1), ∃ R₀ ∈ V i, Dominates R R₀ := by
    intro i hi R hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := (hT i hi).2.1.1 hR
    exact ⟨R₀, hR₀, hd⟩
  have hne0 : ∀ m, m ≤ L + 1 → (V m).Nonempty → ∀ i ≤ m, (V i).Nonempty := by
    intro m
    induction m with
    | zero => intro _ h i hi; rw [Nat.le_zero.1 hi]; exact h
    | succ m ih =>
      intro hm h i hi
      rcases Nat.lt_or_ge i (m + 1) with hlt | hge
      · obtain ⟨R', hR'⟩ := h
        obtain ⟨R₀, hR₀, -⟩ := hst m (by omega) R' hR'
        exact ih (by omega) ⟨R₀, hR₀⟩ i (by omega)
      · rw [show i = m + 1 by omega]; exact h
  have hne : ∀ i ≤ L + 1, (V i).Nonempty := hne0 (L + 1) le_rfl ⟨R, hRL⟩
  have hov := WindowHypotheses.liesOver_zero hst
  have hV0 : IsNormalVariety (V 0) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hw0 (hne 0 (Nat.zero_le _))
  have hTidl : IsCoherentIdeal (V 0) T := hw0.2.2.2.2.2.1.1
  have hW : ∀ i ≤ L + 1, _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.WindowHypotheses (p := p) F eqv (V i) (pullback (V 0) T) r₀ := by
    intro i
    induction i with
    | zero => intro _; exact WindowHypotheses.windowHypotheses_congr F (fun R hR => (hI.pull_self hV0 hTidl hR).symm) hw0
    | succ i ih =>
      intro hi
      have hwi := ih (by omega)
      have hVi : IsNormalVariety (V i) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hwi (hne i (by omega))
      have hts := hT i (by omega)
      have h := h1 hAC hEK (V i) (V (i + 1)) (pullback (V 0) T) (I i) r₀ hwi (Or.inl ⟨hts.1, hts.2.1⟩)
        hts.2.2.1 hts.2.2.2.1
      exact WindowHypotheses.windowHypotheses_congr F (fun R hR => hI.pull_pull hV0 hVi (hov i (by omega))
        (WindowHypotheses.isLocalSubalgebra_of_isOpenSubspace hts.2.1 hR) (hst i (by omega) R hR)) h
  have hVar : ∀ i ≤ L + 1, IsNormalVariety (V i) := fun i hi => WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM (hW i hi) (hne i hi)
  have hQi : ∀ i ≤ L + 1, F.IsAdmissibleIdeal (V i) (pullback (V 0) I₀) := by
    intro i hi
    have hwi := hW i hi
    obtain ⟨Wm, -, hVW⟩ := hwi.1
    have hoo : IsOpenSubspace (V i) (V i) := ⟨subset_rfl, hVW.2⟩
    obtain ⟨a, b, c⟩ := hI.pull_idl hV0 hoo (hov i hi) hq0.1
    refine ⟨a, c F.G hw0.2.2.1 hwi.2.2.1 hq0.2.1, ?_⟩
    intro R hR
    have e := hI.pull_pull (J := F.π) F.var hV0 (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0) (WindowHypotheses.isLocalSubalgebra_of_isOpenSubspace hVW hR) (hov i hi R hR)
    rw [← e]; exact b _ hq0.2.2 R hR
  obtain ⟨Wm, hWm, hVW⟩ := (hW (L + 1) le_rfl).1
  have hoo : IsOpenSubspace (V (L + 1)) (V (L + 1)) := ⟨subset_rfl, hVW.2⟩
  have hJL := hQi (L + 1) le_rfl
  obtain ⟨hJsub, hJspan, Sg, hSgf, -, hSg⟩ := hI.at_pt hoo hJL.1 hRL
  have hSgsub : Sg ⊆ R := fun x hx => hJsub (by rw [hSg]; exact Submodule.subset_span hx)
  obtain ⟨R₀', hR₀', hdR0⟩ := hov (L + 1) le_rfl R hRL
  obtain ⟨Rx, hRx, hdx⟩ := WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0 R₀' hR₀'
  have hdRX : Dominates R Rx := NormalAffineChart.dominates_trans hdR0 hdx
  by_cases hZ : (1 : K) ∈ pullback F.X F.π R
  · refine ⟨1, ?_⟩
    obtain ⟨-, n, hn⟩ := hJL.2.2 R hRL hZ
    rw [one_pow, hJspan] at hn
    rw [hSg]; exact UntiltIdealNormOnTower.spanIn_eq_spanIn_one_of_one_mem hSgsub (by rw [← hSg]; exact hn)
  · obtain ⟨m, hm⟩ := hpr L (by omega) R hRL
    have hVL := hVar L (by omega)
    have hVL1 := hVar (L + 1) le_rfl
    have hovL : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (V (L + 1)) (V L) := fun R' hR' => hst L (by omega) R' hR'
    have hJLi : IsCoherentIdeal (V L) (J L) := (hT L (by omega)).2.2.2.2.2.1.1
    obtain ⟨hpJ, -, -⟩ := hI.pull_idl hVL hoo hovL hJLi
    obtain ⟨hpJsub, -, Tg, -, ⟨f0, hf0T, hf0⟩, hTg⟩ := hI.at_pt hoo hpJ hRL
    have hmR : m ∈ R := hpJsub (by rw [hm]; exact Submodule.subset_span (Set.mem_singleton m))
    have hm0 : m ≠ 0 := by
      rintro rfl
      have h0 : f0 ∈ pullback (V L) (J L) R := by rw [hTg]; exact Submodule.subset_span hf0T
      rw [hm] at h0
      have h0' : f0 ∈ Submodule.span R ({0} : Set K) := h0
      rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at h0'
      exact hf0 h0'
    have key : ∀ w ∈ F.tube {R}, idealNorm (V (L + 1)) (pullback (V 0) I₀) w ^ D L = w.v m := by
      rintro w ⟨hwX, hw1, R', hR', hwc⟩
      rw [Set.mem_singleton_iff.1 hR'] at hwc
      have hpx := F.pπ Rx hRx
      rw [hp] at hpx
      have hpR : (p : K) ∈ pullback F.X F.π R := Submodule.subset_span ⟨Rx, hRx, hdRX, hpx⟩
      have hpU : ¬ IsUnitIn R (p : K) := fun hU => hZ (by
        have h := Submodule.smul_mem (Submodule.span R {f | ∃ R₀ ∈ F.X, Dominates R R₀ ∧ f ∈ F.π R₀})
          (⟨(p : K)⁻¹, hU.2.2⟩ : R) hpR
        rw [Subalgebra.smul_def, smul_eq_mul] at h
        simp only at h
        rwa [inv_mul_cancel₀ hU.2.1] at h)
      have hpR' : (p : K) ∈ R := Subalgebra.natCast_mem R p
      have hwp : w.v (p : K) < 1 := ((hwc.2 _ hpR').2).2 hpU
      have hcx := UntiltIdealNormOnTower.isCentredAt_of_dominates hwc hdRX
      obtain ⟨P, hPo⟩ := hOf K O Vp hAC hBoundedSeminormsArePullbacks j F hp w ⟨hwX, hw1, Rx, hRx, hcx⟩ hwp fun i =>
        ((hwc.2 _ (R.algebraMap_mem (tb i))).2).2 fun hU => hZ (by
          have h := Submodule.smul_mem (Submodule.span R {f | ∃ R₀ ∈ F.X, Dominates R R₀ ∧ f ∈ F.π R₀})
            (⟨(algebraMap Λ K (tb i))⁻¹, hU.2.2⟩ : R) (Submodule.subset_span ⟨Rx, hRx, hdRX, hsc Rx hRx i⟩)
          rw [Subalgebra.smul_def, smul_eq_mul] at h
          simp only at h
          rwa [inv_mul_cancel₀ hU.2.1] at h)
      have hπ1 : idealNorm F.X F.π w < 1 := by
        have h := hP.norm_ops F.var F.idl F.idl ⟨Rx, hRx, hcx⟩
        refine lt_of_le_of_ne h.2.2.2.2.2.1 (fun e => hZ ?_)
        have h1x := (h.2.2.2.2.2.2 Rx hRx hcx).1 e
        exact Submodule.subset_span ⟨Rx, hRx, hdRX, h1x⟩
      have hPc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := (GaussPoint.isCenter_iff_isCenteredAt hPo).2 hwc
      have hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P < 1 := by rw [GaussPoint.untiltIdealNorm_eq_idealNorm hPo]; exact hπ1
      have hPX : P.R ∈ F.X := hPo.1 ▸ hwX
      have hP1 : (1 : K) ∈ F.π P.R := hPo.1 ▸ hw1
      have hPL : P ∈ boundaryPoints (Vp := Vp) (t := tb) F (V (L + 1)) := ⟨⟨hPX, hP1, ⟨R, hRL, hPc⟩, hu⟩, hu⟩
      obtain ⟨R₁, hR₁, hd₁⟩ := hst L (by omega) R hRL
      have hPc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ := MoveCenter.isCenter_of_dominates hPc hd₁
      have hPzL : P ∈ boundaryPoints (Vp := Vp) (t := tb) F (V L) := ⟨⟨hPX, hP1, ⟨R₁, hR₁, hPc₁⟩, hu⟩, hu⟩
      have hup := TowerLevelBound.ballSupNorm_le_untiltIdealNorm_of_isTowerLevel F hV hI hM hP h1 h3 hAC hEK hw0 hq0 hM0 hL hT hpr P hPL
      have hself := hsb hAC (V L) (pullback (V 0) T) r₀ (hW L (by omega)) P hPzL
      have hlow : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V L) (pullback (V 0) I₀) P ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm F (V L) (pullback (V 0) T) (pullback (V 0) I₀) P := by
        unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm
        refine le_csSup ⟨1, ?_⟩ ⟨P, hself, rfl⟩
        rintro x ⟨Q, -, rfl⟩; exact TowerLevelBound.untiltIdealNorm_le_one hP hVL (hQi L (by omega)).1 Q
      have hNL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V L) (pullback (V 0) I₀) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P :=
        WindowHypotheses.untiltIdealNorm_pullback hP hV0 hVL (hov L (by omega)) hq0.1 P ⟨R₁, hR₁, hPc₁⟩
      have hNL1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V (L + 1)) (pullback (V 0) I₀) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P :=
        WindowHypotheses.untiltIdealNorm_pullback hP hV0 hVL1 (hov (L + 1) le_rfl) hq0.1 P ⟨R, hRL, hPc⟩
      have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm F (V L) (pullback (V 0) T) (pullback (V 0) I₀) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P :=
        le_antisymm hup (hNL ▸ hlow)
      have hJeq := (hT L (by omega)).2.2.2.2.2.2 P hPzL
      have hJpull : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V (L + 1)) (pullback (V L) (J L)) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V L) (J L) P :=
        WindowHypotheses.untiltIdealNorm_pullback hP hVL hVL1 hovL hJLi P ⟨R, hRL, hPc⟩
      have hJm : idealNorm (V (L + 1)) (pullback (V L) (J L)) w = w.v m := by
        obtain ⟨⟨g, hg, e⟩, -⟩ := hP.norm hVL1 hRL hwc (Set.finite_singleton m) (Set.singleton_nonempty m)
          (Set.singleton_subset_iff.2 hmR) hm
        rw [Set.mem_singleton_iff.1 hg] at e; exact e
      calc idealNorm (V (L + 1)) (pullback (V 0) I₀) w ^ D L = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V (L + 1)) (pullback (V 0) I₀) P ^ D L := by
            rw [GaussPoint.untiltIdealNorm_eq_idealNorm hPo]
        _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm F (V L) (pullback (V 0) T) (pullback (V 0) I₀) P ^ D L := by rw [hNL1, heq]
        _ = w.v m := by rw [← hJeq, ← hJpull, GaussPoint.untiltIdealNorm_eq_idealNorm hPo, hJm]
    have hD : 0 < D L := (hT L (by omega)).2.2.2.2.1
    obtain ⟨hA, hB⟩ := hPR K j F Wm (V (L + 1)) (pullback (V 0) I₀) R m (D L) hWm hVW hRL hJL.1 hJL.2.2 hmR hm0 hD key
    obtain ⟨g, hgS, hgU⟩ := hA Sg hSgf hSg
    exact ⟨g, hB g (by rw [hSg]; exact Submodule.subset_span hgS) hgU⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
