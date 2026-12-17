import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RegularLogResolutionOfTorsor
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.exists_initialLevel_satisfying_invariant (hBR : FrobeniusLiftBase k p κ red sb tb φ) (hBO : IsAdmissibleBase k p tb B)
    (hT1 : RadiusHypothesisPersists D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb)) (hT0 : StablePrincipalization.RadiusTorsorResolutionIsDomain V (T.X' i).F D.X2.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i)) (RadiusTorsorTower.IsTorsorEquivariant D V tb))
    (hEQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints k tb) (hPS : SeenOnCommonLogResolution k tb) (hRadiusTorsorOverSnc : RadiusTorsorOverSncDomain k p κ red sb tb φ) (hNormalizedBlowupComp : TorusFrameHypotheses.NormalizedBlowupCompOnRadiusTorsor k tb)
    (hEK : EquivarianceIsPreserved D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb)) {I : IdealSheaf k (T.Kf i)}
    (hStableOnEquivariant : ∀ W : PointSpace k D.K₂, (∃ Wm, D.X2.F.IsBlowupModel Wm ∧ IsOpenSubspace W Wm) → D.X2.F.G.IsCoveredByHomogeneousCharts W →
      RadiusTorsorTower.IsTorsorEquivariant D V tb W → RadiusTorsorTower.IsTorsorStableOn D V tb W (pullback W (RadiusTorsorTower.pullToTorsor D I)))
    (hAC : MonicPolynomialsHaveRoots V) (hQP : Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections (T.X' i).F)) (hQP2 : Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections D.X2.F))
    (hπ : ∀ R ∈ (T.X' i).F.X, IsPrincipalAt (T.X' i).F.π R) (hr : 0 < r₀)
    (htr : StablePrincipalization.RadiusExponentLargeEnough p D.X2.F r₀) (lift : LocalSeminorm k (T.Kf i) → LocalSeminorm k D.K₂)
    (hlift : ∀ w ∈ (T.X' i).F.normSphere, lift w ∈ D.X2.F.normSphere ∧ (lift w).RestrictsTo w ∧
      ∀ Vb : PointSpace k (T.Kf i), IsSncDomain (T.X' i).F (fun _ => True) Vb → (∃ R ∈ Vb, w.IsCentredAt R) →
        ∃ R' ∈ radiusTorsor (T.X' i).F Vb r₀ D.Tt, (lift w).IsCentredAt R')
    {n : ℕ} {s₀ ψn ψd : IdealSheaf k (T.Kf i)} {Dn Dd : ℕ} {a : ℝ} {U₀ : Set (LocalSeminorm k (T.Kf i))}
    {U : Fin n → Set (LocalSeminorm k (T.Kf i))} {m₀ e₀ : IdealSheaf k (T.Kf i)} {e : Fin n → IdealSheaf k (T.Kf i)}
    {Vl Ol : Fin n → PointSpace k (T.Kf i)} (hψn : IsStableOnCube V tb B T i ψn) (hψd : IsStableOnCube V tb B T i ψd)
    (hU₀ : U₀ ⊆ (T.X' i).F.normSphere) (hU : ∀ l, U l ⊆ (T.X' i).F.normSphere)
    (hLD : DescentDomains.IsLeafDomainData V tb B T i n s₀ ψn ψd Dn Dd a U₀ U m₀ e₀ e Vl Ol) :
    ∃ (mt : IdealSheaf k D.K₂) (d₀ : LogBlowupTower.TowerLevel (k := k) D.K₂ n),
      RadiusTorsorTower.IsCenterTowerStart D s₀ m₀ mt d₀.W0 ∧ RadiusTorsorTower.TowerInvariant D V tb I ψn ψd Dn Dd U₀ U lift a d₀ d₀ := by
  have := faithfulSMul_extensionField D
  have := faithfulSMul_field T i
  classical
  have hsc := BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (ModelAxioms.chartAxioms k) hBO.2.1 (T.X' i)
  have hsc2 := BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (ModelAxioms.chartAxioms k) hBO.2.1 D.X2
  have hπ2 := TowerLeafDescent.isPrincipalAt_boundaryIdeal (ModelAxioms.chartAxioms k) D.X2
  obtain ⟨hm1, hm2, hm3, he₀, hV₀o, hV₀snc, hV₀inv, hV₀eqv, hU₀c, hleaf⟩ := hLD
  have hψnq := isAdmissibleIdeal_of_isStableOnCube hψn
  have hψdq := isAdmissibleIdeal_of_isStableOnCube hψd
  have hLevelResolution : ∀ l, ∃ (ml J : IdealSheaf k D.K₂), (Vl l).Nonempty → IsRegularLogResolutionOfTorsor (V := V) (tb := tb) D (Vl l) ml J := by
    intro l
    by_cases h : (Vl l).Nonempty
    · obtain ⟨hel, hVlo, hVlP, hVlinv, hVleqv, -⟩ := hleaf l
      obtain ⟨ml, J, hO⟩ := exists_isRegularLogResolutionOfTorsor D hT0 hAC hQP hπ hr htr hel hVlo h (fun R hR => (hVlP R hR).1) hVlinv hVleqv
      exact ⟨ml, J, fun _ => hO⟩
    · exact ⟨fun _ => ∅, fun _ => ∅, fun h' => absurd h' h⟩
  choose ml Jl hml using hLevelResolution
  have hVld : ∀ l, (Vl l).Nonempty → IsSncDomain (T.X' i).F (fun _ => True) (Vl l) := fun l h => by
    obtain ⟨hel, hVlo, hVlP, hVlinv, -⟩ := hleaf l
    exact ⟨⟨_, ⟨e l, isAdmissibleIdeal_of_isStableOnCube hel, rfl⟩, hVlo⟩, h, fun R hR => (hVlP R hR).1, hVlinv, trivial⟩
  have hleafLev : ∀ l, (Vl l).Nonempty → ∀ W : PointSpace k D.K₂,
      WindowHypotheses (p := p) D.X2.F (RadiusTorsorTower.IsTorsorEquivariant D V tb) W (principalIdeal D.Tt) r₀ → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W (radiusTorsor (T.X' i).F (Vl l) r₀ D.Tt) →
      RadiusTorsorTower.IsTowerLevel D V tb I W W ∧ ∀ R ∈ W, IsPrincipalAt (pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D ψn)) R ∧
        IsPrincipalAt (pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D ψd)) R := by
    intro l h W hW hov
    obtain ⟨Wm, hWm, hWo⟩ := hW.1
    obtain ⟨-, -, hVlP, -⟩ := hleaf l
    exact ⟨towerLevel_self_of_radiusTorsorHypothesis D hStableOnEquivariant hπ hr hW, fun R hR =>
      ⟨isPrincipalAt_pullback_of_over_radiusTorsor D hπ hr hψnq (hVld l h) (fun R hR => (hVlP R hR).2.1) hWm hWo hov R hR,
        isPrincipalAt_pullback_of_over_radiusTorsor D hπ hr hψdq (hVld l h) (fun R hR => (hVlP R hR).2.2) hWm hWo hov R hR⟩⟩
  have hcl : ∀ l, ∀ w ∈ U l, (Vl l).Nonempty ∧
      ∃ R ∈ normalizedBlowup (radiusTorsor (T.X' i).F (Vl l) r₀ D.Tt) (ml l), (lift w).IsCentredAt R := by
    intro l w hw
    obtain ⟨-, -, -, -, -, hUlc, -⟩ := hleaf l
    obtain ⟨R, hR, hc⟩ := hUlc w hw
    have h : (Vl l).Nonempty := ⟨R, hR⟩
    exact ⟨h, exists_center_mem_normalizedBlowup_radiusTorsor D hBR hBO hRadiusTorsorOverSnc hπ hr (hVld l h) (hml l h) (hlift w (hU l hw)).1
      ((hlift w (hU l hw)).2.2 _ (hVld l h) ⟨R, hR, hc⟩)⟩
  rcases (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀).eq_empty_or_nonempty with hV0e | hV0ne
  · refine ⟨fun _ => ∅, ⟨∅, fun l => if (Vl l).Nonempty then normalizedBlowup (radiusTorsor (T.X' i).F (Vl l) r₀ D.Tt) (ml l) else ∅,
      fun _ => ∅⟩, ?_, ?_⟩
    · show RadiusTorsorTower.IsCenterTowerStart D s₀ m₀ (fun _ => ∅) ∅
      unfold RadiusTorsorTower.IsCenterTowerStart
      rw [hV0e, radiusTorsor_empty, normalizedBlowup_empty]
      exact ⟨isCoherentIdeal_empty _, isHomogeneousIdeal_empty _ _, fun R hR => absurd hR (Set.notMem_empty R),
        fun R hR => absurd hR (Set.notMem_empty R), rfl⟩
    · refine ⟨towerLevel_empty D hStableOnEquivariant hQP2 htr, fun l => ?_, fun l => ⟨isOpenSubspace_empty _, isOpenSubspace_empty _,
        fun R hR => absurd hR (Set.notMem_empty R)⟩, fun w hw => ?_, fun l => ⟨fun w hw => ?_, fun w hw hlg => ?_⟩⟩
      · dsimp only
        split_ifs with h
        · exact hleafLev l h _ (hml l h).2.2.2.2.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_normalizedBlowup _ _)
        · exact ⟨towerLevel_empty D hStableOnEquivariant hQP2 htr, fun R hR => absurd hR (Set.notMem_empty R)⟩
      · obtain ⟨R, hR, -⟩ := hU₀c w hw
        rw [hV0e] at hR; exact absurd hR (Set.notMem_empty R)
      · obtain ⟨h, hc⟩ := hcl l w hw
        dsimp only; rw [if_pos h]; exact hc
      · obtain ⟨-, -, -, -, -, -, hOl0, -, -, hOlc⟩ := hleaf l
        obtain ⟨R, hR, -⟩ := hOlc w hw hlg
        have h0 := hOl0.1 hR
        rw [hV0e] at h0; exact absurd h0 (Set.notMem_empty R)
  · have hV0d : IsSncDomain (T.X' i).F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i)) (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) :=
      ⟨⟨_, ⟨e₀, isAdmissibleIdeal_of_isStableOnCube he₀, rfl⟩, hV₀o⟩, hV0ne, hV₀snc, hV₀inv, hV₀eqv⟩
    obtain ⟨m0, J0, h0⟩ := exists_isRegularLogResolutionOfTorsor D hT0 hAC hQP hπ hr htr he₀ hV₀o hV0ne hV₀snc hV₀inv hV₀eqv
    let Vs : Fin (n + 1) → PointSpace k D.K₂ := Fin.cases
      (normalizedBlowup (radiusTorsor (T.X' i).F (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) r₀ D.Tt) m0)
      (fun l => if (Vl l).Nonempty then normalizedBlowup (radiusTorsor (T.X' i).F (Vl l) r₀ D.Tt) (ml l)
        else normalizedBlowup (radiusTorsor (T.X' i).F (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) r₀ D.Tt) m0)
    let Is : Fin (n + 1) → IdealSheaf k D.K₂ := Fin.cases J0 (fun l => if (Vl l).Nonempty then Jl l else J0)
    have hVs0 : Vs 0 = normalizedBlowup (radiusTorsor (T.X' i).F (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) r₀ D.Tt) m0 := rfl
    have hIs0 : Is 0 = J0 := rfl
    have hVsS : ∀ l, (Vl l).Nonempty → Vs l.succ = normalizedBlowup (radiusTorsor (T.X' i).F (Vl l) r₀ D.Tt) (ml l) := fun l h => by
      simp only [Vs, Fin.cases_succ, if_pos h]
    have hIsS : ∀ l, (Vl l).Nonempty → Is l.succ = Jl l := fun l h => by
      simp only [Is, Fin.cases_succ, if_pos h]
    have hyp : ∀ l, D.X2.F.IsAdmissibleIdeal D.X2.F.X (Is l) ∧ IsOpenSubspace (Vs l) (normalizedBlowup D.X2.F.X (Is l)) ∧ (Vs l).Nonempty ∧
        D.X2.F.G.IsCoveredByHomogeneousCharts (Vs l) ∧ ∀ R ∈ Vs l, IsStrictNormalCrossingsPrincipal (pullback D.X2.F.X D.X2.F.π) R := by
      intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · exact properties_of_isRegularLogResolutionOfTorsor D h0
      · by_cases h : (Vl l).Nonempty
        · rw [hVsS l h, hIsS l h]; exact properties_of_isRegularLogResolutionOfTorsor D (hml l h)
        · simp only [Vs, Is, Fin.cases_succ, if_neg h]; exact properties_of_isRegularLogResolutionOfTorsor D h0
    obtain ⟨Vst, hmm, hop, hcen⟩ := hEQ D.K₂ (i + 1) D.X2.F hsc2 n Is Vs hyp
    obtain ⟨mm0, hmm01, hmm02, hmm03, hVst0, hsnc0⟩ := hmm 0
    rw [hVs0] at hmm01 hmm02 hmm03 hVst0
    obtain ⟨mt, hmt1, hmt2, hmt3, hmteq⟩ := hNormalizedBlowupComp (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀ _ m0 mm0 hsc hr D.rad hπ
      (forget_isEquivariant hV0d) h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1.2.2.1 hmm01 hmm02 hmm03
    have hW0win : WindowHypotheses (p := p) D.X2.F (RadiusTorsorTower.IsTorsorEquivariant D V tb) (Vst 0) (principalIdeal D.Tt) r₀ := by
      rw [hVst0]; exact radiusTorsorHypothesis_normalizedBlowup hT1 hAC hEK h0.2.2.2.2.1 hmm01 hmm02 hmm03 (hVst0 ▸ hsnc0)
    have hWl : ∀ l, (Vl l).Nonempty → WindowHypotheses (p := p) D.X2.F (RadiusTorsorTower.IsTorsorEquivariant D V tb) (Vst l.succ) (principalIdeal D.Tt) r₀ ∧
        Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (Vst l.succ) (radiusTorsor (T.X' i).F (Vl l) r₀ D.Tt) ∧ ∃ mm, IsCoherentIdeal (normalizedBlowup (radiusTorsor (T.X' i).F (Vl l) r₀ D.Tt) (ml l)) mm ∧
          D.X2.F.G.IsHomogeneousIdeal (normalizedBlowup (radiusTorsor (T.X' i).F (Vl l) r₀ D.Tt) (ml l)) mm ∧
          (∀ R ∈ normalizedBlowup (radiusTorsor (T.X' i).F (Vl l) r₀ D.Tt) (ml l), IsMonomialIdealAt (frameBoundaryIdeal D.X2.F) mm R) ∧
          Vst l.succ = normalizedBlowup (normalizedBlowup (radiusTorsor (T.X' i).F (Vl l) r₀ D.Tt) (ml l)) mm := by
      intro l h
      obtain ⟨mm, h1, h2, h3, hV, hs⟩ := hmm l.succ
      rw [hVsS l h] at h1 h2 h3 hV
      refine ⟨?_, ?_, mm, h1, h2, h3, hV⟩
      · rw [hV]; exact radiusTorsorHypothesis_normalizedBlowup hT1 hAC hEK (hml l h).2.2.2.2.1 h1 h2 h3 (hV ▸ hs)
      · rw [hV]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_normalizedBlowup _ _) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_normalizedBlowup _ _)
    have hc0 : ∀ w ∈ (T.X' i).F.normSphere, (∃ R ∈ normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀, w.IsCentredAt R) →
        (∃ R ∈ Vs 0, (lift w).IsCentredAt R) ∧ ∃ R ∈ Vst 0, (lift w).IsCentredAt R := by
      intro w hw hc
      have c1 := exists_center_mem_normalizedBlowup_radiusTorsor D hBR hBO hRadiusTorsorOverSnc hπ hr (forget_isEquivariant hV0d) h0 (hlift w hw).1 ((hlift w hw).2.2 _ (forget_isEquivariant hV0d) hc)
      refine ⟨c1, ?_⟩
      obtain ⟨R, hR, hcR⟩ := c1
      obtain ⟨Wm, hWm, hWo⟩ := h0.2.2.2.1.1
      rw [hVst0]
      exact exists_center_mem_normalizedBlowup hWm hWo h0.2.2.2.1.2.2.2.1 hmm01 hmm02 hmm03 (hlift w hw).1 hR hcR
    have hcS : ∀ l, (Vl l).Nonempty → ∀ w ∈ U l, ∃ R ∈ Vst l.succ, (lift w).IsCentredAt R := by
      intro l h w hw
      obtain ⟨-, R, hR, hcR⟩ := hcl l w hw
      obtain ⟨-, -, mm, h1, h2, h3, hV⟩ := hWl l h
      obtain ⟨Wm, hWm, hWo⟩ := (hml l h).2.2.2.1.1
      rw [hV]
      exact exists_center_mem_normalizedBlowup hWm hWo (hml l h).2.2.2.1.2.2.2.1 h1 h2 h3 (hlift w (hU l hw)).1 hR hcR
    refine ⟨mt, ⟨Vst 0, fun l => if (Vl l).Nonempty then Vst l.succ else ∅,
      fun l => if (Vl l).Nonempty then Vst 0 ∩ Vst l.succ else ∅⟩, ⟨hmt1, hmt2, hmt3, ?_, ?_⟩, ?_⟩
    · show ∀ R ∈ _, _
      rw [hmteq, ← hVst0]; exact hsnc0
    · show Vst 0 = _
      rw [hmteq]; exact hVst0
    refine ⟨towerLevel_self_of_radiusTorsorHypothesis D hStableOnEquivariant hπ hr hW0win, fun l => ?_, fun l => ?_, fun w hw => ?_,
      fun l => ⟨fun w hw => ?_, fun w hw hlg => ?_⟩⟩
    · dsimp only
      split_ifs with h
      · exact hleafLev l h _ (hWl l h).1 (hWl l h).2.1
      · exact ⟨towerLevel_empty D hStableOnEquivariant hQP2 htr, fun R hR => absurd hR (Set.notMem_empty R)⟩
    · dsimp only
      split_ifs with h
      · exact hop l.succ
      · exact ⟨isOpenSubspace_empty _, isOpenSubspace_empty _, fun R hR => absurd hR (Set.notMem_empty R)⟩
    · obtain ⟨R, hR, hc, -⟩ := hU₀c w hw
      exact (hc0 w (hU₀ hw) ⟨R, hR, hc⟩).2
    · have h := (hcl l w hw).1
      dsimp only; rw [if_pos h]; exact hcS l h w hw
    · obtain ⟨-, hVlo, -, hVlinv, -, -, hOl0, hOll, hOlinv, hOlc⟩ := hleaf l
      obtain ⟨R, hR, hc⟩ := hOlc w hw hlg
      have h : (Vl l).Nonempty := ⟨R, hOll.1 hR⟩
      have hwL := hU l hw
      have hL2 := (hlift w hwL).1
      have hOd : IsSncDomain (T.X' i).F (fun _ => True) (Ol l) :=
        ⟨⟨_, ⟨e₀, isAdmissibleIdeal_of_isStableOnCube he₀, rfl⟩, ⟨hOl0.1.trans hV₀o.1, hOl0.2⟩⟩, ⟨R, hR⟩,
          fun R hR => hV₀snc R (hOl0.1 hR), hOlinv, trivial⟩
      have cY := (hlift w hwL).2.2 _ hOd ⟨R, hR, hc⟩
      obtain ⟨hmod0, -, hinv0, hgood0⟩ := hRadiusTorsorOverSnc hBR (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀ _ hsc hr D.rad hπ (forget_isEquivariant hV0d)
      obtain ⟨hmodl, -, hinvl, hgoodl⟩ := hRadiusTorsorOverSnc hBR (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀ _ hsc hr D.rad hπ (hVld l h)
      have ho0 := isOpenSubspace_radiusTorsor (F₂ := D.X2.F) (T := D.Tt) (isAdmissibleIdeal_of_isStableOnCube he₀) hV₀o hOl0 hOlinv hV₀inv hπ hr D.rad
      have hol := isOpenSubspace_radiusTorsor (F₂ := D.X2.F) (T := D.Tt) (isAdmissibleIdeal_of_isStableOnCube (hleaf l).1) hVlo hOll hOlinv hVlinv hπ hr D.rad
      have hO0 := properties_of_isRegularLogResolutionOfTorsor D h0
      have hOl := properties_of_isRegularLogResolutionOfTorsor D (hml l h)
      have hps1 := hPS D.K₂ (i + 1) D.X2.F hsc2 hπ2 _ _ _ m0 (ml l) J0 (Jl l) (lift w) hmod0 hmodl hinv0 hinvl
        (fun R hR => (hgood0 R hR).1) (fun R hR => (hgoodl R hR).1) h0.1 h0.2.1 h0.2.2.1 hO0.2.2.2.2
        (hml l h).1 (hml l h).2.1 (hml l h).2.2.1 hOl.2.2.2.2 hO0.1 hO0.2.1 hOl.1 hOl.2.1 ho0 hol hL2 cY
      have hps2 := hPS D.K₂ (i + 1) D.X2.F hsc2 hπ2 _ _ _ (ml l) m0 (Jl l) J0 (lift w) hmodl hmod0 hinvl hinv0
        (fun R hR => (hgoodl R hR).1) (fun R hR => (hgood0 R hR).1) (hml l h).1 (hml l h).2.1 (hml l h).2.2.1
        hOl.2.2.2.2 h0.1 h0.2.1 h0.2.2.1 hO0.2.2.2.2 hOl.1 hOl.2.1 hO0.1 hO0.2.1 hol ho0 hL2 cY
      have ht0 : lift w ∈ D.X2.F.tube (Vs 0) := by
        obtain ⟨R', hR', hc'⟩ := (hc0 w hwL ⟨R, hOl0.1 hR, hc⟩).1
        exact ⟨hL2.1.1, hL2.1.2.1, R', hR', hc'⟩
      have htl : lift w ∈ D.X2.F.tube (Vs l.succ) := by
        obtain ⟨-, R', hR', hc'⟩ := hcl l w hw
        rw [hVsS l h]
        exact ⟨hL2.1.1, hL2.1.2.1, R', hR', hc'⟩
      have hce := hcen l.succ (lift w) hL2 ht0 htl
      rw [hIs0, hIsS l h] at hce
      dsimp only; rw [if_pos h]
      exact hce hps1 hps2
end

end RegularLogResolutionOfTorsor
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel
