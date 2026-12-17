import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerOfLogBlowupSteps
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallSupNormBound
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K tb) (eqv : PointSpace Λ K → Prop)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.towerTopIdealSinglyGenerated_of_regularLogSteps (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) (hP : ValuativePointProperties Λ) {κ : Type u} [Field κ] [CharP κ p]
    (hOf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.SeminormPointLiftsToUntiltPoint Λ tb κ p) (hPR : PrincipalOfNormPowEqMonomial Λ)
    (hNV : NormalizedBlowupIsVariety Λ) (h1 : RadiusHypothesisPersists F om eqv) (hsp : SchwarzLemmaOnRadiusBall (Vp := Vp) tb F eqv)
    (hsb : MemOwnClosedRadiusBall (Vp := Vp) tb F eqv) (hsh : ExistsTubePointSameCoherentNormsInUnitBall Vp tb F eqv) (hp : F.p = p)
    (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F tb) : RadiusTorsorTower.PrincipalAfterTowerOfLogSteps F om eqv κ := by
  intro hAC hBoundedSeminormsArePullbacks hEK V V' I J mm D T I₀ r₀ M L hw0 hq0 hM0 hL hT R hRL
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hT' : LogBlowupTower.IsTowerOfLogBlowupSteps F (om := om) V V' I J mm D T I₀ (L + 1) := hT
  have hst := LogBlowupTower.exists_dominated_of_mem_succ F hT'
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
  have hW := LogBlowupTower.windowHypotheses_pullback_of_isTowerOfLogBlowupSteps F hV hI hM hNV h1 hAC hEK hw0 hT' hne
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
  · obtain ⟨m, hm⟩ := (hT L (by omega)).2.2 R hRL
    have hts := (hT L (by omega)).1
    have hVL := hVar L (by omega)
    have hVL1 := hVar (L + 1) le_rfl
    have hovL : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (V (L + 1)) (V L) := fun R' hR' => hst L (by omega) R' hR'
    have hJLi : IsCoherentIdeal (V L) (J L) := hts.2.2.2.2.2.1.1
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
      have hup := LogBlowupTowerBound.ballSupNorm_le_untiltIdealNorm_of_isTowerOfLogBlowupSteps F hV hI hM hP hNV h1 hsp hsb hsh hAC hEK hw0 hq0 hM0 hL hT' P hPL
      have hself := hsb hAC (V L) (pullback (V 0) T) r₀ (hW L (by omega)) P hPzL
      have hlow : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V L) (pullback (V 0) I₀) P ≤ ballSupNorm F (V L) (pullback (V 0) T) (pullback (V 0) I₀) P := by
        unfold ballSupNorm
        refine le_csSup ⟨1, ?_⟩ ⟨P, hself, rfl⟩
        rintro x ⟨Q, -, rfl⟩; exact TowerLevelBound.untiltIdealNorm_le_one hP hVL (hQi L (by omega)).1 Q
      have hNL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V L) (pullback (V 0) I₀) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P :=
        WindowHypotheses.untiltIdealNorm_pullback hP hV0 hVL (hov L (by omega)) hq0.1 P ⟨R₁, hR₁, hPc₁⟩
      have hNL1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V (L + 1)) (pullback (V 0) I₀) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P :=
        WindowHypotheses.untiltIdealNorm_pullback hP hV0 hVL1 (hov (L + 1) le_rfl) hq0.1 P ⟨R, hRL, hPc⟩
      have heq : ballSupNorm F (V L) (pullback (V 0) T) (pullback (V 0) I₀) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) I₀ P :=
        le_antisymm hup (hNL ▸ hlow)
      have hJeq := hts.2.2.2.2.2.2 P hPzL
      have hJpull : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V (L + 1)) (pullback (V L) (J L)) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V L) (J L) P :=
        WindowHypotheses.untiltIdealNorm_pullback hP hVL hVL1 hovL hJLi P ⟨R, hRL, hPc⟩
      have hJm : idealNorm (V (L + 1)) (pullback (V L) (J L)) w = w.v m := by
        obtain ⟨⟨g, hg, e⟩, -⟩ := hP.norm hVL1 hRL hwc (Set.finite_singleton m) (Set.singleton_nonempty m)
          (Set.singleton_subset_iff.2 hmR) hm
        rw [Set.mem_singleton_iff.1 hg] at e; exact e
      calc idealNorm (V (L + 1)) (pullback (V 0) I₀) w ^ D L = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V (L + 1)) (pullback (V 0) I₀) P ^ D L := by
            rw [GaussPoint.untiltIdealNorm_eq_idealNorm hPo]
        _ = ballSupNorm F (V L) (pullback (V 0) T) (pullback (V 0) I₀) P ^ D L := by rw [hNL1, heq]
        _ = w.v m := by rw [← hJeq, ← hJpull, GaussPoint.untiltIdealNorm_eq_idealNorm hPo, hJm]
    have hD : 0 < D L := hts.2.2.2.2.1
    obtain ⟨hA, hB⟩ := hPR K j F Wm (V (L + 1)) (pullback (V 0) I₀) R m (D L) hWm hVW hRL hJL.1 hJL.2.2 hmR hm0 hD key
    obtain ⟨g, hgS, hgU⟩ := hA Sg hSgf hSg
    exact ⟨g, hB g (by rw [hSg]; exact Submodule.subset_span hgS) hgU⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
