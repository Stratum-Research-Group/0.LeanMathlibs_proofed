import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

section
variable {Λ K₂ : Type u} [CommRing Λ] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  {mt : ℕ} {t : Fin mt → Λ} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.untiltIdealNorm_pullback_eq_of_over (hPt : ValuativePointProperties Λ) (hTo : UntiltPointHasSeminorm Λ t) (hCy : UntiltFieldIsValued Vp) {W₀ W W' : PointSpace Λ K₂} {Y : IdealSheaf Λ K₂}
    (hW₀ : IsNormalVariety W₀) (hW : IsNormalVariety W) (hW' : IsNormalVariety W') (hWo : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W W₀) (hW'o : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W' W₀)
    (hW'W : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W' W) (hY : IsCoherentIdeal W₀ Y) {Q : UntiltPoint Vp Λ K₂ t} {R' : Subalgebra Λ K₂} (hR' : R' ∈ W')
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W' (pullback W₀ Y) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W (pullback W₀ Y) Q := by
  obtain ⟨w, hw⟩ := hTo K₂ p O Vp hCy Q
  rw [untiltIdealNorm_eq_idealNorm_of_liesOver hw, untiltIdealNorm_eq_idealNorm_of_liesOver hw]
  have hc' : w.IsCentredAt R' := (isCenter_iff_isCenteredAt_of_liesOver hw R').1 hc
  obtain ⟨R, hR, hd⟩ := hW'W R' hR'
  rw [hPt.norm_pull hW₀ hW' hW'o hY ⟨R', hR', hc'⟩, hPt.norm_pull hW₀ hW hWo hY ⟨R, hR, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates hc' hd⟩]

variable {j : ℕ} {F₂ : EquivariantBoundaryVariety Λ K₂ (0 + 1)} {V₀ : PointSpace Λ K₂} {T : K₂} {I₀ : IdealSheaf Λ K₂} {r₀ L : ℕ}
  {Vs : ℕ → PointSpace Λ K₂} {Is Js : ℕ → IdealSheaf Λ K₂} {Ds : ℕ → ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.exists_isCentredAt_of_isBlowupTower (hN : NormalizedBlowupProperties Λ) (hM : ModelProperties Λ) (hTX : IsBlowupTower Vp t F₂ V₀ T I₀ r₀ L Vs Is Js Ds)
    {w₂ : LocalSeminorm Λ K₂} (hw : w₂ ∈ F₂.tube F₂.X) (hc0 : ∃ R ∈ V₀, w₂.IsCentredAt R) :
    ∀ i ≤ L, ∃ R ∈ Vs i, w₂.IsCentredAt R := by
  intro i
  induction i with
  | zero => intro _; rw [hTX.1]; exact hc0
  | succ i ih =>
    intro hi
    obtain ⟨R, hR, hc⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨⟨W, hW, hVW⟩, -, hinv, -⟩ := hTX.2.1 i (Nat.le_of_succ_le hi)
    obtain ⟨hst, hnbl, -⟩ := hTX.2.2.1 i hi
    obtain ⟨R', hR', hc'⟩ := exists_isCentredAt_normalizedBlowup hN hM hW hVW hinv ⟨hst.1.1, hst.1.2.1, hst.1.2.2.1⟩ hw hR hc
    exact ⟨R', hnbl ▸ hR', hc'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.isNormalVariety_of_isBlowupTower (hV : VarietyProperties Λ) (hM : ModelProperties Λ) (hTX : IsBlowupTower Vp t F₂ V₀ T I₀ r₀ L Vs Is Js Ds)
    (hne : ∀ i ≤ L, (Vs i).Nonempty) :
    ∀ i ≤ L, IsNormalVariety (Vs i) ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (Vs i) F₂.X ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (Vs i) V₀ := by
  intro i
  induction i with
  | zero =>
    intro hi
    obtain ⟨⟨W, hW, hVW⟩, -⟩ := hTX.2.1 0 hi
    have h := isNormalVariety_of_isOpenSubspace hV hM hW hVW (hne 0 hi)
    refine ⟨h.1, h.2, ?_⟩
    rw [hTX.1]; exact liesOver_self V₀
  | succ i ih =>
    intro hi
    obtain ⟨⟨W, hW, hVW⟩, -⟩ := hTX.2.1 (i + 1) hi
    have h := isNormalVariety_of_isOpenSubspace hV hM hW hVW (hne (i + 1) hi)
    refine ⟨h.1, h.2, ?_⟩
    have hnbl := (hTX.2.2.1 i hi).2.1
    rw [hnbl]
    exact liesOver_trans (liesOver_normalizedBlowup _ _) (ih (Nat.le_of_succ_le hi)).2.2

end

section
variable {Λ K₂ : Type u} [CommRing Λ] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  {mt : ℕ} {t : Fin mt → Λ} {κ : Type u} [Field κ] [CharP κ p]

variable {F₂ : EquivariantBoundaryVariety Λ K₂ (0 + 1)} {V₀ : PointSpace Λ K₂} {T : K₂} {I₀ : IdealSheaf Λ K₂} {r₀ L : ℕ}
  {Vs : ℕ → PointSpace Λ K₂} {Is Js : ℕ → IdealSheaf Λ K₂} {Ds : ℕ → ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.constantOnDisc_of_isBlowupTower (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hPt : ValuativePointProperties Λ) (hTo : UntiltPointHasSeminorm Λ t) (hCy : UntiltFieldIsValued Vp)
    (hAC : MonicPolynomialsHaveRoots Vp) (hT5 : ConstancyPreservedByTowerLevel (Vp := Vp) (t := t) F₂ (fun _ _ => False) (fun _ => True))
    (hTX : IsBlowupTower Vp t F₂ V₀ T I₀ r₀ L Vs Is Js Ds)
    (hvar : ∀ i ≤ L, IsNormalVariety (Vs i) ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (Vs i) F₂.X ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (Vs i) V₀) (hq : F₂.IsAdmissibleIdeal V₀ I₀)
    (hV₀i : F₂.G.IsCoveredByHomogeneousCharts V₀) {P : UntiltPoint Vp Λ K₂ t} (hP : ∀ i ≤ L, P ∈ boundaryPoints (Vp := Vp) (t := t) F₂ (Vs i))
    (h0 : IsConstOnUnitBall F₂ V₀ V₀ (pullback V₀ I₀) P) :
    ∀ i ≤ L, IsConstOnUnitBall F₂ (Vs i) (Vs i) (pullback V₀ I₀) P ∧
      ∀ Q, InUnitBall (frameBoundaryIdeal F₂) (Vs i) P Q ↔ InUnitBall (frameBoundaryIdeal F₂) V₀ P Q := by
  have hv0 := hvar 0 (Nat.zero_le _)
  rw [hTX.1] at hv0
  intro i
  induction i with
  | zero => intro _; rw [hTX.1]; exact ⟨h0, fun _ => Iff.rfl⟩
  | succ i ih =>
    intro hi
    have hil : i ≤ L := Nat.le_of_succ_le hi
    obtain ⟨ihc, ihb⟩ := ih hil
    have hwin := hTX.2.1 i hil
    obtain ⟨hst, hnbl, -, hkeep⟩ := hTX.2.2.1 i hi
    have hqi : F₂.IsAdmissibleIdeal (Vs i) (pullback V₀ I₀) :=
      isAdmissibleIdeal_pullback hB hV hI hv0.1 (hvar i hil).1 (hvar i hil).2.2 hv0.2.1 hV₀i hwin.2.2.1 hq
    obtain ⟨-, hball, hc3⟩ := hT5 hAC (Vs i) (Vs (i + 1)) (pullback V₀ (principalIdeal T)) (pullback V₀ I₀) (Is i) (Js i) r₀
      (Ds i) hwin hqi hst hkeep P (hP (i + 1) hi) ihc
    refine ⟨fun Q hQ => ?_, fun Q => (hball Q).trans (ihb Q)⟩
    obtain ⟨R', hR', hsg, hmon⟩ := hQ
    have hov : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (Vs (i + 1)) (Vs i) := by rw [hnbl]; exact liesOver_normalizedBlowup _ _
    rw [untiltIdealNorm_pullback_eq_of_over Vp hPt hTo hCy hv0.1 (hvar i hil).1 (hvar (i + 1) hi).1 (hvar i hil).2.2
        (hvar (i + 1) hi).2.2 hov hq.1 hR' hsg.2.1,
      untiltIdealNorm_pullback_eq_of_over Vp hPt hTo hCy hv0.1 (hvar i hil).1 (hvar (i + 1) hi).1 (hvar i hil).2.2
        (hvar (i + 1) hi).2.2 hov hq.1 hR' hsg.1]
    exact hc3 Q ⟨R', hR', hsg, hmon⟩

end

section
variable {Λ K₂ : Type u} [CommRing Λ] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  {mt : ℕ} {t : Fin mt → Λ} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.untiltIdealNorm_pullback_eq_of_isCenter (hPt : ValuativePointProperties Λ) (hTo : UntiltPointHasSeminorm Λ t) (hCy : UntiltFieldIsValued Vp) {W₀ W W' : PointSpace Λ K₂} {Y : IdealSheaf Λ K₂}
    (hW₀ : IsNormalVariety W₀) (hW : IsNormalVariety W) (hW' : IsNormalVariety W') (hWo : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W W₀) (hW'o : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W' W₀)
    (hY : IsCoherentIdeal W₀ Y) {Q : UntiltPoint Vp Λ K₂ t} {R R' : Subalgebra Λ K₂} (hR : R ∈ W) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) (hR' : R' ∈ W')
    (hc' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W (pullback W₀ Y) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W' (pullback W₀ Y) Q := by
  obtain ⟨w, hw⟩ := hTo K₂ p O Vp hCy Q
  rw [untiltIdealNorm_eq_idealNorm_of_liesOver hw, untiltIdealNorm_eq_idealNorm_of_liesOver hw,
    hPt.norm_pull hW₀ hW hWo hY ⟨R, hR, (isCenter_iff_isCenteredAt_of_liesOver hw R).1 hc⟩,
    hPt.norm_pull hW₀ hW' hW'o hY ⟨R', hR', (isCenter_iff_isCenteredAt_of_liesOver hw R').1 hc'⟩]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.isDominatedByMonomials_of_unitDisc_subset (hN : NormalizedBlowupProperties Λ) (hPt : ValuativePointProperties Λ) (hTo : UntiltPointHasSeminorm Λ t) (hCy : UntiltFieldIsValued Vp) (hDominatedOfConstOnUnitBall : DominatedByMonomialsOfConstOnUnitBallOfPrincipalBoundary Λ Vp t)
    (hCP : ConstOnUnitBallOfPrincipal Λ Vp t) {j : ℕ} {F : EquivariantBoundaryVariety Λ K₂ j} (hp : F.p = p) (hsc : BoundaryContainsParameters F t)
    (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) {s s' : IdealSheaf Λ K₂} {V V' : PointSpace Λ K₂}
    (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s') (hVo : IsOpenSubspace V (normalizedBlowup F.X s)) (hV'o : IsOpenSubspace V' (normalizedBlowup F.X s'))
    (hVs : ∀ R ∈ V, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) (hV's : ∀ R ∈ V', IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) (hVv : IsNormalVariety V) (hV'v : IsNormalVariety V')
    (hVX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V F.X) (hV'X : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V' F.X) {w : LocalSeminorm Λ K₂} (hwL : w ∈ F.normSphere) {R R' : Subalgebra Λ K₂}
    (hR : R ∈ V) (hc : w.IsCentredAt R) (hR' : R' ∈ V') (hc' : w.IsCentredAt R') {P : UntiltPoint Vp Λ K₂ t} (hPw : P.LiesOver w)
    (hPV : P ∈ boundaryPoints (Vp := Vp) (t := t) F V) (hPV' : P ∈ boundaryPoints (Vp := Vp) (t := t) F V')
    (hball : ∀ Q, InUnitBall (frameBoundaryIdeal F) V P Q → InUnitBall (frameBoundaryIdeal F) V' P Q) : IsDominatedByMonomials F s s' w := by
  refine hDominatedOfConstOnUnitBall K₂ j F hp hsc hπ s s' V w P hs hs' hVo hVs hwL ⟨R, hR, hc⟩ hPw hPV (fun Q hQ => ?_)
  have hQ' := hball Q hQ
  obtain ⟨R₁, hR₁, hsg, -⟩ := hQ
  obtain ⟨R₂, hR₂, hsg', hmon'⟩ := hQ'
  have hpr : IsPrincipalAt (pullback F.X s') R' := (hN.var F.var hs'.1).2.2.1 R' (hV'o.1 hR')
  have hcon := hCP K₂ j F (normalizedBlowup F.X s') V' s' P R' ⟨s', hs', rfl⟩ hV'o hV's hs' hPV' hR'
    ((isCenter_iff_isCenteredAt_of_liesOver hPw R').2 hc') hpr Q ⟨R₂, hR₂, hsg', hmon'⟩
  rw [untiltIdealNorm_pullback_eq_of_isCenter Vp hPt hTo hCy F.var hVv hV'v hVX hV'X hs'.1 hR₁ hsg.2.1 hR₂ hsg'.2.1,
    untiltIdealNorm_pullback_eq_of_isCenter Vp hPt hTo hCy F.var hVv hV'v hVX hV'X hs'.1 hR₁ hsg.1 hR₂ hsg'.1]
  exact hcon

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
