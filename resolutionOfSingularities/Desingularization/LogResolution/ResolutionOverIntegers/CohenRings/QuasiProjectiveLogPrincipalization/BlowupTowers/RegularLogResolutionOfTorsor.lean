import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorOverSncDomain
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StablePullbackToRadiusTorsor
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


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u
namespace RegularLogResolutionOfTorsor
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution  

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogGeometryFoundations k] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.TorsorPullbackAxioms k] [Field K] [Algebra k K]
  [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i r₀ : ℕ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower.RadiusTorsorFrame T i r₀)
  {nb : ℕ} {tb : Fin nb → k} {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φ : k →+* k}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.IsRegularLogResolutionOfTorsor (Vb : PointSpace k (T.Kf i)) (m J : IdealSheaf k D.K₂) : Prop :=
  IsCoherentIdeal (radiusTorsor (T.X' i).F Vb r₀ D.Tt) m ∧ D.X2.F.G.IsHomogeneousIdeal (radiusTorsor (T.X' i).F Vb r₀ D.Tt) m ∧
    (∀ R ∈ radiusTorsor (T.X' i).F Vb r₀ D.Tt, IsMonomialIdealAt (frameBoundaryIdeal D.X2.F) m R) ∧
    IsSncDomain D.X2.F (RadiusTorsorTower.IsTorsorEquivariant D V tb) (normalizedBlowup (radiusTorsor (T.X' i).F Vb r₀ D.Tt) m) ∧
    WindowHypotheses (p := p) D.X2.F (RadiusTorsorTower.IsTorsorEquivariant D V tb) (normalizedBlowup (radiusTorsor (T.X' i).F Vb r₀ D.Tt) m) (principalIdeal D.Tt) r₀ ∧
    D.X2.F.IsAdmissibleIdeal D.X2.F.X J ∧ IsOpenSubspace (normalizedBlowup (radiusTorsor (T.X' i).F Vb r₀ D.Tt) m) (normalizedBlowup D.X2.F.X J)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isAdmissibleIdeal_of_isStableOnCube {J : IdealSheaf k (T.Kf i)} (h : IsStableOnCube V tb B T i J) : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.exists_isRegularLogResolutionOfTorsor (hT0 : StablePrincipalization.RadiusTorsorResolutionIsDomain V (T.X' i).F D.X2.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i)) (RadiusTorsorTower.IsTorsorEquivariant D V tb))
    (hAC : MonicPolynomialsHaveRoots V) (hQP : Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections (T.X' i).F))
    (hπ : ∀ R ∈ (T.X' i).F.X, IsPrincipalAt (T.X' i).F.π R) (hr : 0 < r₀)
    (htr : StablePrincipalization.RadiusExponentLargeEnough p D.X2.F r₀) {Vb : PointSpace k (T.Kf i)} {e : IdealSheaf k (T.Kf i)}
    (he : IsStableOnCube V tb B T i e) (ho : IsOpenSubspace Vb (normalizedBlowup (T.X' i).F.X e)) (hne : Vb.Nonempty)
    (hsnc : ∀ R ∈ Vb, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal (T.X' i).F) R) (hinv : (T.X' i).F.G.IsCoveredByHomogeneousCharts Vb)
    (heqv : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i) Vb) : ∃ m J, IsRegularLogResolutionOfTorsor (V := V) (tb := tb) D Vb m J := by
  obtain ⟨V₀, m, h1, h2, h3, rfl, hd, hw, -⟩ :=
    hT0 hAC Vb r₀ D.Tt ⟨⟨_, ⟨e, isAdmissibleIdeal_of_isStableOnCube he, rfl⟩, ho⟩, hne, hsnc, hinv, heqv⟩ hQP hπ hr D.rad htr
  obtain ⟨W, ⟨J, hJ, rfl⟩, hWo⟩ := hd.1
  exact ⟨m, J, h1, h2, h3, hd, hw, hJ, hWo⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.forget_isEquivariant {Vb : PointSpace k (T.Kf i)} (h : IsSncDomain (T.X' i).F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i)) Vb) :
    IsSncDomain (T.X' i).F (fun _ => True) Vb := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.exists_center_mem_normalizedBlowup_radiusTorsor (hBR : FrobeniusLiftBase k p κ red sb tb φ) (hBO : IsAdmissibleBase k p tb B) (hRadiusTorsorOverSncDomain : RadiusTorsorOverSncDomain k p κ red sb tb φ) (hπ : ∀ R ∈ (T.X' i).F.X, IsPrincipalAt (T.X' i).F.π R) (hr : 0 < r₀)
    {Vb : PointSpace k (T.Kf i)} (hVd : IsSncDomain (T.X' i).F (fun _ => True) Vb) {m J : IdealSheaf k D.K₂}
    (hO : IsRegularLogResolutionOfTorsor (V := V) (tb := tb) D Vb m J) {w : LocalSeminorm k D.K₂} (hw : w ∈ D.X2.F.normSphere)
    (hc : ∃ R ∈ radiusTorsor (T.X' i).F Vb r₀ D.Tt, w.IsCentredAt R) :
    ∃ R ∈ normalizedBlowup (radiusTorsor (T.X' i).F Vb r₀ D.Tt) m, w.IsCentredAt R := by
  have := faithfulSMul_extensionField D
  have := faithfulSMul_field T i
  obtain ⟨⟨W, hW, hWo⟩, -, hinv, -⟩ := hRadiusTorsorOverSncDomain hBR (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀ Vb
    (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (ModelAxioms.chartAxioms k) hBO.2.1 _) hr D.rad hπ hVd
  obtain ⟨R, hR, hcR⟩ := hc
  exact exists_center_mem_normalizedBlowup hW hWo hinv hO.1 hO.2.1 hO.2.2.1 hw hR hcR

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.pullback_congr {W : PointSpace k D.K₂} {Y Y' : IdealSheaf k D.K₂} (h : ∀ R ∈ W, Y R = Y' R) (S : Subalgebra k D.K₂) :
    pullback W Y S = pullback W Y' S := by
  unfold pullback; congr 1; ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isTorsorStableOn_pullback_pullToTorsor (hCy : UntiltFieldIsValued V) {J : IdealSheaf k (T.Kf i)} (hUp : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (RadiusTorsorTower.IsTorsorStableOn D V tb) (RadiusTorsorTower.pullToTorsor D J))
    (hπ : ∀ R ∈ (T.X' i).F.X, IsPrincipalAt (T.X' i).F.π R) (hr : 0 < r₀) (hJ : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J)
    {W Wm : PointSpace k D.K₂} (hWm : D.X2.F.IsBlowupModel Wm) (hWo : IsOpenSubspace W Wm) (hinv : D.X2.F.G.IsCoveredByHomogeneousCharts W)
    (heqv : RadiusTorsorTower.IsTorsorEquivariant D V tb W) : RadiusTorsorTower.IsTorsorStableOn D V tb W (pullback W (RadiusTorsorTower.pullToTorsor D J)) := by
  have := faithfulSMul_extensionField D
  have := faithfulSMul_field T i
  rcases W.eq_empty_or_nonempty with he | hne
  · subst he
    exact ⟨isCoherentIdeal_empty _, isHomogeneousIdeal_empty _ _, fun R hR => absurd hR (Set.notMem_empty R), fun P hP => by
      obtain ⟨-, -, ⟨R, hR, -⟩, -⟩ := hP; exact absurd hR (Set.notMem_empty R)⟩
  obtain ⟨hWv, hov⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) hWm hWo hne
  have hX := D.X2.F.var
  have hPU := (TorsorPullbackAxioms.pq (k := k) (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀ J D.rad hπ hr hJ).2
  have hWX : ∀ R ∈ W, pullback W (RadiusTorsorTower.pullToTorsor D J) R = pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D J) R := by
    intro R hR
    have hloc : ∀ S ∈ W, IsLocalSubalgebra S := fun S hS => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TowerBlowupStep.isLocalSubalgebra_of_isOpenSubspace hWo hS
    show pullback W (pullToExtension (T.X' i).F.X J) R = pullback D.X2.F.X (pullToExtension (T.X' i).F.X J) R
    rw [pullback_congr D (fun S hS => (hPU S (hloc S hS) (hov S hS)).symm) R]
    exact (ModelAxioms.idealSheafProperties k).pull_pull hX hWv hov (hloc R hR) ⟨R, hR, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_refl R⟩
  have hq : D.X2.F.IsAdmissibleIdeal W (pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D J)) :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isAdmissibleIdeal_pullback (ModelAxioms.chartAxioms k) (ModelAxioms.varietyProperties k) (ModelAxioms.idealSheafProperties k) hX hWv hov (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_self _) D.X2.F.inv hinv hUp.1
  have hq' := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isAdmissibleIdeal_congr hq (fun R hR => (hWX R hR).symm)
  refine ⟨hq'.1, hq'.2.1, hq'.2.2, fun P hP Q hm => ?_⟩
  obtain ⟨R, hR, hPQ, -⟩ := heqv.2 P hP Q hm
  have hlev : ∀ (Q' : UntiltPoint V k D.K₂ tb), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q' R →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W (pullback W (RadiusTorsorTower.pullToTorsor D J)) Q' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm D.X2.F.X (RadiusTorsorTower.pullToTorsor D J) Q' := by
    intro Q' hc
    obtain ⟨R₀, hR₀, hd⟩ := hov R hR
    obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k tb D.K₂ p O V hCy Q'
    have hc0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q' R₀ := (TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R₀).2 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates ((TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R).1 hc) hd)
    rw [TorusFrameHypotheses.untiltIdealNorm_congr hWX Q', TorusFrameHypotheses.untiltIdealNorm_pullback_eq_of_isCenter V (ModelAxioms.pointProperties k) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k tb) hCy hX hWv hX hov (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_self _)
      hUp.1.1 hR hc hR₀ hc0]
    exact TorusFrameHypotheses.untiltIdealNorm_congr (fun S hS => (ModelAxioms.idealSheafProperties k).pull_self hX hUp.1.1 hS) Q'
  obtain ⟨R₀, hR₀, hd⟩ := hov R hR
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k tb D.K₂ p O V hCy P
  have hP0 : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := tb) D.X2.F D.X2.F.X := ⟨hP.1, hP.2.1,
    ⟨R₀, hR₀, (TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R₀).2 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates ((TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R).1 hPQ.1) hd)⟩, hP.2.2.2⟩
  rw [hlev Q hPQ.2.1, hlev P hPQ.1]
  exact hUp.2.2.2.2 P hP0 Q hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.properties_of_isRegularLogResolutionOfTorsor {Vb : PointSpace k (T.Kf i)} {m J : IdealSheaf k D.K₂} (h : IsRegularLogResolutionOfTorsor (V := V) (tb := tb) D Vb m J) :
    D.X2.F.IsAdmissibleIdeal D.X2.F.X J ∧ IsOpenSubspace (normalizedBlowup (radiusTorsor (T.X' i).F Vb r₀ D.Tt) m) (normalizedBlowup D.X2.F.X J) ∧
      (normalizedBlowup (radiusTorsor (T.X' i).F Vb r₀ D.Tt) m).Nonempty ∧ D.X2.F.G.IsCoveredByHomogeneousCharts (normalizedBlowup (radiusTorsor (T.X' i).F Vb r₀ D.Tt) m) ∧
      ∀ R ∈ normalizedBlowup (radiusTorsor (T.X' i).F Vb r₀ D.Tt) m, IsStrictNormalCrossingsPrincipal (pullback D.X2.F.X D.X2.F.π) R :=
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2, h.2.2.2.1.2.1, h.2.2.2.1.2.2.2.1, h.2.2.2.1.2.2.1⟩
end

end RegularLogResolutionOfTorsor
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel
