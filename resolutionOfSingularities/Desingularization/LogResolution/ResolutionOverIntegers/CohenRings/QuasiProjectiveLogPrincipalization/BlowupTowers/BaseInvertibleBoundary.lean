import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StablePullbackToRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StableExtensionAtLevels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorOverSncDomain
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor dominatingPart)
universe u

namespace BaseBoundaryVariety

section
variable {k : Type u} [CommRing k]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ} {t : Fin m → k}

def baseInvertibleBoundaryVariety {K : Type u} [Field K] [Algebra k K] {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (h : IsAdmissibleBase k p t B) : InvertibleBoundaryVariety k K 0 p t :=
  ⟨B.F, h.1, h.2.1, fun R hR => (B.snc R hR).2⟩

omit [Fact p.Prime] in
theorem boundaryContainsParameters_frameOverBase {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] (hBase : ChartAxioms k) {F₀ : EquivariantBoundaryVariety k K 0} (h : BoundaryContainsParameters F₀ t) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') :
    BoundaryContainsParameters X'.F t := by
  intro R hR i
  rw [X'.piEq R hR]
  obtain ⟨-, R1, hR1, hd1⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase K K' F₀ l X' R hR
  unfold pullToExtension spanIn
  apply Submodule.subset_span
  exact ⟨algebraMap k K (t i), ⟨R1, hR1, hd1, h R1 hR1 i⟩, (IsScalarTower.algebraMap_apply k K K' (t i)).symm⟩

theorem isCenter_of_dominates {K' : Type u} [Field K'] [Algebra k K'] {V : PerfectCompleteValuation p O} {P : UntiltPoint V k K' t}
    {R R₀ : Subalgebra k K'} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) (hd : Dominates R R₀) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  constructor
  · intro hlt hu
    exact ((hc.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hnu
    have hn : f ∈ nonUnitsIn R₀ := ⟨hf, hnu⟩
    exact (hc.2 f (hd.1 hf)).2.2 (hd.2 hn).2

theorem untiltTube_subset_of_dominates {K' : Type u} [Field K'] [Algebra k K'] {V : PerfectCompleteValuation p O} {j : ℕ} (F : EquivariantBoundaryVariety k K' j)
    {U : PointSpace k K'} (hU : ∀ R ∈ U, ∃ R₀ ∈ F.X, Dominates R R₀) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) F U ⊆ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) F F.X := by
  rintro P ⟨h1, h2, ⟨R, hR, hc⟩, h4⟩
  obtain ⟨R₀, hR₀, hd⟩ := hU R hR
  exact ⟨h1, h2, ⟨R₀, hR₀, isCenter_of_dominates hc hd⟩, h4⟩

end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e mt : ℕ} (sb : Fin e → k) (t : Fin mt → k) (φ : k →+* k)

theorem radiusTorsorResolutionIsDomain_of_frobeniusLiftBase (hT0 : InitialTorsorConditionOnTorusFrames k p κ red sb t φ) (hRadiusTorsorOverSncDomain : RadiusTorsorOverSncDomain k p κ red sb t φ)
    (hG1 : StableExtensionAtLevel.HasStableExtensionAtEveryLevel k p κ red sb t φ) (hUp : StablePullbackToRadiusTorsor k p κ red sb t φ)
    (hLa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup k) (hLb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) (hb : ChartAxioms k) (hgr : GradingProperties k) (hv : VarietyProperties k) (hm : ModelProperties k) (hk : KrullDomainProperty k)
    (hnf : NormalizationFinite k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) :
    FrobeniusLiftBase k p κ red sb t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
      [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
      (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i r₀ : ℕ) (D : RadiusTorsorTower.RadiusTorsorFrame T i r₀),
      StablePrincipalization.RadiusTorsorResolutionIsDomain V (T.X' i).F D.X2.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' i)) (RadiusTorsorTower.IsTorsorEquivariant D V t) := by
  intro hBR K _ _ _ O _ _ _ V B T hAx hGV hAdmissibleBase i r₀ D
  have : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  intro hAC W r₀' Tt hVd hQ hπ hr hRadiusTorsor htr
  obtain ⟨hAC', hBoundedSeminormsArePullbacks, hCy, hRC, hBig⟩ := hGV
  have hVd' : IsSncDomain (T.X' i).F (fun _ => True) W :=
    ⟨hVd.1, hVd.2.1, hVd.2.2.1, hVd.2.2.2.1, trivial⟩
  have hsc := boundaryContainsParameters_frameOverBase hb hAdmissibleBase.2.1 (T.X' i)
  have hOrd : IsAdmissiblePerfectValuationFor k p κ t D.X2.F V :=
    ⟨D.X2.pEq.trans hAdmissibleBase.1, boundaryContainsParameters_frameOverBase hb hAdmissibleBase.2.1 D.X2, hBoundedSeminormsArePullbacks, hCy, hRC, hBig (i + 1) D.K₂ D.X2⟩
  obtain ⟨V₀, m, hmI, hmInv, hmM, hV₀, hdom, hwin, hlift⟩ :=
    hT0 hBR (T.Kf i) D.K₂ i (T.X' i).F D.X2.F O V hsc hOrd hAC W r₀' Tt hVd' hQ hπ hr hRadiusTorsor htr
  obtain ⟨⟨Wm, hWm, hWo⟩, hne, hsnc, hinv, heqv⟩ := hVd
  have hgood : ∀ R ∈ W, IsLogRegular (frameBoundaryIdeal (T.X' i).F) R := by
    intro R hR
    obtain ⟨⟨C, -⟩, -⟩ := hsnc R hR
    exact ⟨C⟩
  obtain ⟨s, hsQ, hsO⟩ := hG1 hBR K O V B T hAx ⟨hAC', hBoundedSeminormsArePullbacks, hCy, hRC, hBig⟩ hAdmissibleBase i hAC hBoundedSeminormsArePullbacks
    (hBig i (T.Kf i) (T.X' i)) W Wm hWm hWo hne hinv hgood heqv
  obtain ⟨-, hopen⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.torsorOpenInPulledModel hb hgr hv hm hk hnf hI hN (T.X' i).F D.X2.F W s r₀' Tt hsQ.1 hsO hinv hπ hr hRadiusTorsor
  have hupQ := hUp hBR K O V B T hAx ⟨hAC', hBoundedSeminormsArePullbacks, hCy, hRC, hBig⟩ hAdmissibleBase i r₀ D s hsQ.2
  obtain ⟨-, hUne, hUinv, hUpt⟩ := hRadiusTorsorOverSncDomain hBR (T.Kf i) D.K₂ i (T.X' i).F D.X2.F Tt r₀' W hsc hr hRadiusTorsor hπ hVd'
  have hdomU : ∀ R ∈ radiusTorsor (T.X' i).F W r₀' Tt, ∃ R₀ ∈ D.X2.F.X, Dominates R R₀ := by
    intro R hR
    obtain ⟨R₀, hR₀, _, _, _, _, _, _, hd⟩ := hopen.1 hR
    exact ⟨R₀, hR₀, hd⟩
  have hstabU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t (some B.N) D.X2 D.X2.F.X (radiusTorsor (T.X' i).F W r₀' Tt)
      (pullToExtension (T.X' i).F.X s) := by
    obtain ⟨h1, h2, h3, h4⟩ := hupQ.2
    exact ⟨h1, h2, h3, fun P hP Q hQm => h4 P (untiltTube_subset_of_dominates D.X2.F hdomU hP) Q hQm⟩
  have hbase : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase B.F (some B.N) := ⟨B.N_pos, B.snc⟩
  have hEqU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) D.X2 (radiusTorsor (T.X' i).F W r₀' Tt) :=
    (hLa K D.K₂ p O V κ red e mt sb t φ hBR hAC hCy (baseInvertibleBoundaryVariety hAdmissibleBase) (some B.N) (i + 1) D.X2 hbase (pullToExtension (T.X' i).F.X s)
      (radiusTorsor (T.X' i).F W r₀' Tt) hupQ.1 hopen hUne hUinv (fun R hR => (hUpt R hR).1) hstabU).1
  have hEq0 : RadiusTorsorTower.IsTorsorEquivariant D V t V₀ := by
    rw [hV₀]
    exact (hLb K D.K₂ p O V κ red e mt sb t φ hBR hAC hCy (baseInvertibleBoundaryVariety hAdmissibleBase) (some B.N) (i + 1) D.X2 hbase
      (normalizedBlowup D.X2.F.X (pullToExtension (T.X' i).F.X s)) (radiusTorsor (T.X' i).F W r₀' Tt) ⟨_, hupQ.1, rfl⟩ hopen hUinv
      hEqU).2 m hmI hmInv hmM
  exact ⟨V₀, m, hmI, hmInv, hmM, hV₀, ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2.1, hEq0⟩,
    ⟨hwin.1, hwin.2.1, hwin.2.2.1, hEq0, hwin.2.2.2.2⟩, hlift⟩

end

end BaseBoundaryVariety
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
