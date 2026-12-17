import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerStepOfWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StableExtensionEqualization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SncPrincipalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace LogStepPreservation
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.leafStepAtEveryLevel_of_windowProposition (hFN : FiniteNormalization k) (hWin : WindowPropositionWithoutLevelIdeals k p κ red sb tb φ) (hInst : RadiusTorsorTower.TowerPropertiesAtRadiusTorsor k p κ red sb tb φ) (hOm : OpenMovesPreserveCenterOnRadiusTorsor k p κ red sb tb φ)
    (hPsi : ExistsMonomialPowersOfLogRatio k p κ red sb tb φ) (hLoc : SncPrincipalLocusIsOpenInvariant k tb)
    (hBall : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O),
      BoundedSeminormsArePullbacks V κ → UnitBallEqOfBlowupAgreement k V tb) : LeafStepAtEveryLevel k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ V B T hG hGV hBO i r₀ D I ψn ψd Dn Dd _hI hψn hψd hDn hDd
    Vb₀ W₀ Vb W Oc I' J₀ D₀ Ul lift x' x h0 hl hψ hOc0 hOcW hOcInv hts0 hJ0 hlift hUW hUOc hx
  have := baseProperty_of_frobeniusLiftBase hBR hFN
  have := faithfulSMul_field D
  have hFl : FaithfulSMul k (T.Kf i) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have h2 := FaithfulSMul.algebraMap_injective k D.K₂
    rw [IsScalarTower.algebraMap_eq k (T.Kf i) D.K₂] at h2
    intro a b hab
    exact h2 (by rw [RingHom.comp_apply, RingHom.comp_apply, hab])
  have hAC := hGV.1
  have hBoundedSeminormsArePullbacks := hGV.2.1
  have hBE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V tb D.X2.F := hGV.2.2.2.2 (i+1) D.K₂ D.X2
  have hCP : TorusFrameHypotheses.ConstOnUnitBallOfPrincipal k V tb := constantOfPrincipal_of_normalizedBlowupVariety k V tb (ModelAxioms.normalizedBlowupIsVariety k)
  have hprem : WindowPremises k p κ tb (BaseBoundaryVariety.baseInvertibleBoundaryVariety hBO) (some B.N) V := ⟨hBO.2.2,
    fun N hN => by obtain rfl := Option.some_injective _ hN; exact ⟨B.N_pos, B.snc⟩, hGV.2.1, hGV.2.2.1, hGV.2.2.2.1⟩
  obtain ⟨hLO0, hWH0, -, hst0⟩ := h0
  obtain ⟨hLO, hWH, -, hst⟩ := hl
  obtain ⟨Wm0, hWm0, hW0m⟩ := hWH0.1
  obtain ⟨Wm, hWm, hWmW⟩ := hWH.1
  have eT0 : ∀ R ∈ W₀, pullback Vb₀ (RadiusTorsorTower.radiusVarIdeal D) R = RadiusTorsorTower.radiusVarIdeal D R := fun R hR => pullback_eq_spanIn_singleton_of_forall_eq (fun _ _ => rfl) (hLO0 R hR)
  have eT : ∀ R ∈ W, pullback Vb (RadiusTorsorTower.radiusVarIdeal D) R = RadiusTorsorTower.radiusVarIdeal D R := fun R hR => pullback_eq_spanIn_singleton_of_forall_eq (fun _ _ => rfl) (hLO R hR)
  have eI : ∀ {Y Z Zm : PointSpace k D.K₂}, D.X2.F.IsBlowupModel Zm → IsOpenSubspace Z Zm → RadiusTorsorTower.IsTorsorStableOn D V tb Z (pullback Y (RadiusTorsorTower.pullToTorsor D I)) →
      ∀ R ∈ Z, pullback Y (RadiusTorsorTower.pullToTorsor D I) R = RadiusTorsorTower.pullToTorsor D I R := by
    intro Y Z Zm hZm hZ hs R hR
    obtain ⟨f, hf, hf0⟩ := exists_mem_ne_zero_of_isOpenSubspace hZ hs.1 hR
    obtain ⟨R₀, hR₀, hd0, R₁, hR₁, hd1⟩ := exists_dominated_of_ne_zero_mem_pullback_pullToExtension hf hf0
    have hvar := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) hZm hZ ⟨R, hR⟩).1
    exact pullback_pullToExtension_eq (ModelAxioms.varietyProperties k) (T.X' i).F.var
      (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isLocalSubalgebra_comapBase (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullbackUnderDomination.isLocalSubalgebra_of_mem (ModelAxioms.chartAxioms k) (ModelAxioms.varietyProperties k) hvar hR)) hR₀ hd0 hR₁ hd1
  have eI0 := eI hWm0 hW0m hst0
  have eIW := eI hWm hWmW hst
  have hWHq0 := windowHypotheses_congr hWH0 eT0
  have hWHq := windowHypotheses_congr hWH eT
  have hwin := hWin hBR K D.K₂ (BaseBoundaryVariety.baseInvertibleBoundaryVariety hBO) (some B.N) (i+1) D.X2 O V hprem (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (ModelAxioms.chartAxioms k) hBO.2.1 D.X2) hBE hAC W (RadiusTorsorTower.radiusVarIdeal D) r₀ hWHq
  obtain ⟨Dl, Jl, hDl, hJlst, hJleq⟩ := hwin.1 _ hst
  obtain ⟨hI'st, -, -, hsnc0, hD0, hJ0st, hJ0eq⟩ := hts0
  obtain ⟨J'', hJ''st, hover, hJlpr⟩ := (hInst hBR K O V B T hG hGV hBO i r₀ D).2.1 hAC hBoundedSeminormsArePullbacks hBE
    (hOm hBR K O V B T hG hGV hBO i r₀ D) W₀ W Oc (RadiusTorsorTower.radiusVarIdeal D) (RadiusTorsorTower.pullToTorsor D I) I' J₀ Jl r₀ D₀ Dl hWHq0 hWHq hwin.2.1
    hOc0 hOcW hOcInv
    ⟨isIdealSheaf_congr hst0.1 eI0, isInvariantIdealSheaf_congr hst0.2.1 eI0, isCosupportedIn_congr hst0.2.2.1 eI0⟩
    ⟨isIdealSheaf_congr hst.1 eIW, isInvariantIdealSheaf_congr hst.2.1 eIW, isCosupportedIn_congr hst.2.2.1 eIW⟩
    (isMonomialRadiusStable_congr eT0 hI'st) hD0 (isMonomialRadiusStable_congr eT0 hJ0st)
    (fun P hP => by rw [hJ0eq P hP, ballSupNorm_congr eT0 eI0])
    (fun R hR => ⟨hsnc0 R hR.1, hJ0 R hR.1⟩) hDl hJlst
    (fun P hP => by rw [hJleq P hP, ballSupNorm_congr (fun _ _ => rfl) eIW])
  obtain ⟨aa, bb, haa, hbb, hiff⟩ := hPsi hBR K O V B T hG hGV hBO i r₀ D ψn ψd Dn Dd hψn hψd hDn hDd W
    ⟨Wm, hWm, hWmW⟩ hWH.2.2.1 hWH.2.1 hψ
  have hDD : (0 : ℝ) < (Dn : ℝ) * Dd := mul_pos (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega))
  obtain ⟨Iw, hIwst, hW3⟩ := hwin.2.2.1 Jl J'' aa bb _ _ hJlst hJ''st haa hbb
    (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hx hDD))
  obtain ⟨hW'o, hW'inv⟩ := hLoc D.K₂ (i+1) D.X2.F (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (ModelAxioms.chartAxioms k) hBO.2.1 _) (TowerLeafDescent.isPrincipalAt_boundaryIdeal (ModelAxioms.chartAxioms k) _) W Wm Iw Jl hWm hWmW hWH.2.2.1 hIwst.1 hIwst.2.1 hIwst.2.2.1 hJlst.1
    hJlst.2.1
  have hprem3 : ∀ w ∈ Ul, ∀ P : UntiltPoint V k D.K₂ tb, P.LiesOver (lift w) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W aa P ≤ Real.exp ((Dn : ℝ) * Dd * x) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W bb P →
      ∀ R₀ ∈ normalizedBlowup W J'', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ → IsStrictNormalCrossingsPrincipal (pullback D.X2.F.X D.X2.F.π) R₀ ∧ IsPrincipalAt (pullback W Jl) R₀ := by
    intro w hw P hP hle R₀ hR₀ hc₀
    obtain ⟨hL, hres⟩ := hlift w hw
    obtain ⟨R, hR, hc⟩ := hUW w hw
    have hvar := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) hWm hWmW ⟨R, hR⟩).1
    have hlg := (hiff w (lift w) P hL hres hP ⟨R, hR, hc⟩ x).1 hle
    obtain ⟨Ro, hRo, hco⟩ := hUOc w hw hlg
    obtain ⟨R₂, hR₂, hd₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hR₀
    have hc₂ : (lift w).IsCentredAt R₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates ((TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hP R₀).1 hc₀) hd₂
    have e : R₂ = Ro := (ModelAxioms.pointProperties k).cen_uniq hvar hR₂ (hOcW.1 hRo) hc₂ hco
    have hov : R₀ ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W J'') Oc := ⟨hR₀, Ro, hRo, e ▸ hd₂⟩
    have hov' : R₀ ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup W₀ I') Oc := hover ▸ hov
    exact ⟨hsnc0 R₀ hov'.1, hJlpr R₀ hov⟩
  have hcen : ∀ w ∈ Ul, ∀ P : UntiltPoint V k D.K₂ tb, P.LiesOver (lift w) →
      ∃ R ∈ {R | R ∈ normalizedBlowup W Iw ∧ IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R ∧ IsPrincipalAt (pullback W Jl) R}, (lift w).IsCentredAt R := by
    intro w hw P hP
    obtain ⟨hL, -⟩ := hlift w hw
    obtain ⟨R, hR, hc⟩ := hUW w hw
    obtain ⟨R₁, hR₁, hc₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_isCentredAt_normalizedBlowup (ModelAxioms.normalizedBlowupProperties k) (ModelAxioms.modelProperties k) hWm hWmW hWH.2.2.1
      ⟨hIwst.1, hIwst.2.1, hIwst.2.2.1⟩ hL.1 hR hc
    have hPz : P ∈ boundaryPoints (Vp := V) (t := tb) D.X2.F W := TorusFrameHypotheses.mem_boundaryPoints_of_liesOver_of_isCentredAt hL hP hR hc
    have hπ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm D.X2.F.X D.X2.F.π P = Real.exp (-1) := by rw [TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hP]; exact hL.2
    have h1 := (hW3 P hPz hπ (hprem3 w hw P hP)).1 R₁ hR₁ ((TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hP R₁).2 hc₁)
    exact ⟨R₁, ⟨hR₁, h1.1, h1.2⟩, hc₁⟩
  have hXv : IsNormalVariety D.X2.F.X := D.X2.F.var
  have htr : ∀ (A B : PointSpace k D.K₂) (J : IdealSheaf k D.K₂) (Q : UntiltPoint V k D.K₂ tb), IsNormalVariety A → LiesOver A D.X2.F.X →
      IsNormalVariety B → LiesOver B D.X2.F.X → IsCoherentIdeal D.X2.F.X J → (∃ R ∈ A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) → (∃ R ∈ B, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm A (pullback D.X2.F.X J) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm B (pullback D.X2.F.X J) Q := by
    intro A B J Q hA hAo hB hBo hJ hcA hcB
    rw [WindowHypotheses.untiltIdealNorm_pullback (ModelAxioms.pointProperties k) hXv hA hAo hJ Q hcA, WindowHypotheses.untiltIdealNorm_pullback (ModelAxioms.pointProperties k) hXv hB hBo hJ Q hcB]
  refine ⟨Iw, Jl, Dl, {R | R ∈ normalizedBlowup W Iw ∧ IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R ∧ IsPrincipalAt (pullback W Jl) R},
    ⟨isMonomialRadiusStable_congr (fun R hR => (eT R hR).symm) hIwst, hW'o, hW'inv, fun R hR => hR.2.1, hDl,
      isMonomialRadiusStable_congr (fun R hR => (eT R hR).symm) hJlst,
      fun P hP => by rw [hJleq P hP, ballSupNorm_congr (fun R hR => (eT R hR).symm) (fun _ _ => rfl)]⟩,
    fun R hR => hR.2.2, fun w hw => ?_, fun w hw hlg => ?_⟩
  · obtain ⟨hL, -⟩ := hlift w hw
    obtain ⟨P, hP⟩ := hBE (lift w) ⟨hL.1, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.idealNorm_boundaryIdeal_lt_one hL⟩
    exact hcen w hw P hP
  · intro P hP
    obtain ⟨hL, hres⟩ := hlift w hw
    obtain ⟨Ro, hRo, hco⟩ := hUOc w hw (hlg.trans hx.le)
    obtain ⟨R0', hR0', hc0'⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_isCentredAt_normalizedBlowup (ModelAxioms.normalizedBlowupProperties k) (ModelAxioms.modelProperties k) hWm0 hW0m hWH0.2.2.1
      ⟨hI'st.1, hI'st.2.1, hI'st.2.2.1⟩ hL.1 (hOc0.1 hRo) hco
    obtain ⟨R₁, hR₁, hc₁⟩ := hcen w hw P hP
    have hP0 : P ∈ boundaryPoints (Vp := V) (t := tb) D.X2.F (normalizedBlowup W₀ I') := TorusFrameHypotheses.mem_boundaryPoints_of_liesOver_of_isCentredAt hL hP hR0' hc0'
    have hP1 : P ∈ boundaryPoints (Vp := V) (t := tb) D.X2.F {R | R ∈ normalizedBlowup W Iw ∧ IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R ∧ IsPrincipalAt (pullback W Jl) R} :=
      TorusFrameHypotheses.mem_boundaryPoints_of_liesOver_of_isCentredAt hL hP hR₁ hc₁
    have hPz : P ∈ boundaryPoints (Vp := V) (t := tb) D.X2.F W := TorusFrameHypotheses.mem_boundaryPoints_of_liesOver_of_isCentredAt hL hP (hOcW.1 hRo) hco
    have hπ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm D.X2.F.X D.X2.F.π P = Real.exp (-1) := by rw [TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hP]; exact hL.2
    have hle' := (hiff w (lift w) P hL hres hP ⟨Ro, hOcW.1 hRo, hco⟩ x').2 hlg
    obtain ⟨hC1, hC2⟩ := (hW3 P hPz hπ (hprem3 w hw P hP)).2 hle'
    have hballs := hBall O V hBoundedSeminormsArePullbacks hAC D.K₂ (i+1) D.X2.F (D.X2.pEq.trans hBO.1) (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (ModelAxioms.chartAxioms k) hBO.2.1 _)
      (TowerLeafDescent.isPrincipalAt_boundaryIdeal (ModelAxioms.chartAxioms k) _) W W₀ Oc
      {R | R ∈ normalizedBlowup W Iw ∧ IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R ∧ IsPrincipalAt (pullback W Jl) R} I' J'' Iw P
      ⟨Wm, hWm, hWmW⟩ ⟨Wm0, hWm0, hW0m⟩ hOc0 hOcW hWH.2.2.1 hOcInv
      ⟨hJ''st.1, hJ''st.2.1, hJ''st.2.2.1⟩ ⟨hIwst.1, hIwst.2.1, hIwst.2.2.1⟩ hI'st.1 hover hsnc0 hW'o hW'inv
      (fun R hR => hR.2.1) hP1
      ⟨Ro, hRo, (TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hP Ro).2 hco⟩ hC1 hC2
    have hW0v := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) hWm0 hW0m ⟨_, hOc0.1 hRo⟩
    have hWv := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) hWm hWmW ⟨_, hOcW.1 hRo⟩
    have hV0v : IsNormalVariety (normalizedBlowup W₀ I') := ((ModelAxioms.normalizedBlowupProperties k).var hW0v.1 hI'st.1).1
    have hV0o : LiesOver (normalizedBlowup W₀ I') D.X2.F.X := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_normalizedBlowup W₀ I') hW0v.2
    have hYv : IsNormalVariety (normalizedBlowup W Iw) := ((ModelAxioms.normalizedBlowupProperties k).var hWv.1 hIwst.1).1
    have hV1v : IsNormalVariety {R | R ∈ normalizedBlowup W Iw ∧ IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R ∧ IsPrincipalAt (pullback W Jl) R} :=
      (ModelAxioms.varietyProperties k).openVar D.K₂ _ (normalizedBlowup W Iw) hYv hW'o ⟨R₁, hR₁⟩
    have hV1o : LiesOver {R | R ∈ normalizedBlowup W Iw ∧ IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R ∧ IsPrincipalAt (pullback W Jl) R} D.X2.F.X :=
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_of_subset hW'o.1) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_normalizedBlowup W Iw) hWv.2)
    obtain ⟨M0, hM0, hV0M⟩ := exists_isBlowupModel_isOpenSubspace_normalizedBlowup (ModelAxioms.normalizedBlowupProperties k) (ModelAxioms.modelProperties k) hWm0 hW0m ⟨_, hOc0.1 hRo⟩ hWH0.2.2.1
      ⟨hI'st.1, hI'st.2.1, hI'st.2.2.1⟩
    obtain ⟨M1, hM1, hYM⟩ := exists_isBlowupModel_isOpenSubspace_normalizedBlowup (ModelAxioms.normalizedBlowupProperties k) (ModelAxioms.modelProperties k) hWm hWmW ⟨_, hOcW.1 hRo⟩ hWH.2.2.1
      ⟨hIwst.1, hIwst.2.1, hIwst.2.2.1⟩
    have hcQ : ∀ {A : PointSpace k D.K₂} {Q : UntiltPoint V k D.K₂ tb}, InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) A P Q → ∃ R ∈ A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R :=
      fun ⟨R, hR, hs, _⟩ => ⟨R, hR, hs.2.1⟩
    have hcP0 : ∃ R ∈ normalizedBlowup W₀ I', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := ⟨R0', hR0', (TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hP R0').2 hc0'⟩
    have hcP1 : ∃ R ∈ {R | R ∈ normalizedBlowup W Iw ∧ IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R ∧ IsPrincipalAt (pullback W Jl) R}, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R :=
      ⟨R₁, hR₁, (TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hP R₁).2 hc₁⟩
    refine ⟨hP0, hP1, fun J hJQ _ => ⟨fun hpr Q hQ => ?_, fun hpr Q hQ => ?_⟩⟩
    · have hQ' := (hballs Q).1 hQ
      have hcst := hCP D.K₂ (i+1) D.X2.F M1 _ J P R₁ hM1 (isOpenSubspace_trans hW'o hYM) (fun R hR => hR.2.1) hJQ hP1 hR₁
        ((TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hP R₁).2 hc₁) (hpr R₁ hR₁) Q hQ'
      rw [htr _ _ J Q hV0v hV0o hV1v hV1o hJQ.1 (hcQ hQ) (hcQ hQ'),
        htr _ _ J P hV0v hV0o hV1v hV1o hJQ.1 hcP0 hcP1]
      exact hcst
    · have hQ' := (hballs Q).2 hQ
      have hcst := hCP D.K₂ (i+1) D.X2.F M0 _ J P R0' hM0 hV0M hsnc0 hJQ hP0 hR0'
        ((TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hP R0').2 hc0') (hpr R0' hR0') Q hQ'
      rw [htr _ _ J Q hV1v hV1o hV0v hV0o hJQ.1 (hcQ hQ) (hcQ hQ'),
        htr _ _ J P hV1v hV1o hV0v hV0o hJQ.1 hcP1 hcP0]
      exact hcst

end
end LogStepPreservation

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.towerStepExists_of_unitBallEq_of_sncLocusOpen (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k) (hFN : FiniteNormalization k)
    (hM2 : MonomialNormOnUnitBall.MonomialNormLeSupOnUnitBall k p κ red sb tb φ) (hWin : WindowPropositionWithoutLevelIdeals k p κ red sb tb φ) (hEQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints k tb)
    (hInst : RadiusTorsorTower.TowerPropertiesAtRadiusTorsor k p κ red sb tb φ) (hEK : RadiusTorsorAtLevel.EquivariancePreservedOnRadiusTorsors k p κ red sb tb φ) (hSO : LogStepPreservation.StablePullbackToOpenOfModel k p κ red sb tb φ)
    (hG1 : LogStepPreservation.HasStableExtensionOnRadiusTorsor k p κ red sb tb φ) (hOm : LogStepPreservation.OpenMovesPreserveCenterOnRadiusTorsor k p κ red sb tb φ) (hPsi : LogStepPreservation.ExistsMonomialPowersOfLogRatio k p κ red sb tb φ)
    (hSn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SncLocusOpen k tb) (hSI : JacobianCriterion.SncLocusIsHomogeneous k tb)
    (hBall : FrobeniusLiftBase k p κ red sb tb φ → ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O),
      BoundedSeminormsArePullbacks V κ → LogStepPreservation.UnitBallEqOfBlowupAgreement k V tb) : RadiusTorsorTower.TowerStepExists k p κ red sb tb φ := fun hBR =>
  have := baseProperty_of_frobeniusLiftBase hBR hFN
  towerStepExists_of_windowProposition k p κ red sb tb φ hFN hWin hEK hSO
    (LogStepPreservation.leafStepAtEveryLevel_of_windowProposition k p κ red sb tb φ hFN hWin hInst hOm hPsi (sncPrincipalLocusIsOpenInvariant_of_sncLocusOpen k hSn hSI) (hBall hBR))
    (LongTowerPrincipalization.equalisationAtEveryLevel_of_hasStableExtension k p κ red sb tb φ hFN hM2 hG1 hEQ) hBR

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
