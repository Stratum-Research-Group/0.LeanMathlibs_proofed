import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StableIdealDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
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
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower
universe u

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
  [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i r₀ : ℕ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower.RadiusTorsorFrame T i r₀) (V : PerfectCompleteValuation p O)
  {nb : ℕ} {tb : Fin nb → k} {κ : Type u} [Field κ] [CharP κ p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.ExistsRefinedDescentSpaces (tb : Fin nb → k) {n : ℕ} (s₀ I ψn ψd m₀ : IdealSheaf k (T.Kf i)) (Dn Dd : ℕ) (a' : ℝ) (U₀ : Set (LocalSeminorm k (T.Kf i)))
    (U : Fin n → Set (LocalSeminorm k (T.Kf i))) (lift : LocalSeminorm k (T.Kf i) → LocalSeminorm k D.K₂) : Prop :=
  ∃ (Z0 : PointSpace k D.K₂) (Z : Fin n → PointSpace k D.K₂),
    (Z0.Nonempty → IsSncDomain D.X2.F (RadiusTorsorTower.IsTorsorEquivariant D V tb) Z0) ∧
    (∀ R ∈ Z0, IsPrincipalAt (pullToExtension (T.X' i).F.X I) R ∧ IsPrincipalAt (pullToExtension (T.X' i).F.X s₀) R) ∧
    (∀ w ∈ U₀, ∃ R ∈ Z0, (lift w).IsCentredAt R) ∧
    (∀ w ∈ U₀, IsSeenMonomiallyAt (T.X' i).F s₀ I w → ∃ O' : PointSpace k D.K₂, IsOpenSubspace O' Z0 ∧ D.X2.F.G.IsCoveredByHomogeneousCharts O' ∧
      (∃ R ∈ O', (lift w).IsCentredAt R) ∧ ∃ m', IsCoherentIdeal (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) m' ∧
        (T.X' i).F.G.IsHomogeneousIdeal (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) m' ∧
        (∀ R ∈ normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀, IsMonomialIdealAt (frameBoundaryIdeal (T.X' i).F) m' R) ∧
        IsOpenSubspace (descent (K := T.Kf i) D.X2.F r₀ O') (normalizedBlowup (normalizedBlowup (blowupLogRegularLocus (T.X' i).F s₀) m₀) m')) ∧
    ∀ l, ((Z l).Nonempty → IsSncDomain D.X2.F (RadiusTorsorTower.IsTorsorEquivariant D V tb) (Z l)) ∧ (∀ R ∈ Z l, IsPrincipalAt (pullToExtension (T.X' i).F.X I) R) ∧
      (∀ w ∈ U l, ∃ R ∈ Z l, (lift w).IsCentredAt R) ∧
      ∀ w ∈ U l, logRatioNorm (T.X' i).F ψn ψd Dn Dd w ≤ a' → ∃ O' : PointSpace k D.K₂, IsOpenSubspace O' Z0 ∧ O' ⊆ Z l ∧
        D.X2.F.G.IsCoveredByHomogeneousCharts O' ∧ ∃ R ∈ O', (lift w).IsCentredAt R

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.isNormalVariety_of_isSncDomain (hV : VarietyProperties k) (hMo : ModelProperties k) {Y : PointSpace k D.K₂} {eqv : PointSpace k D.K₂ → Prop}
    (hY : IsSncDomain D.X2.F eqv Y) : IsNormalVariety Y := by
  haveI : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  haveI : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  obtain ⟨⟨Wm, hWm, hVW⟩, hne, -⟩ := hY
  exact (isNormalVariety_of_isOpenSubspace hV hMo hWm hVW hne).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.exists_stableIdeal_descent_forall_principal (hB : ChartAxioms k) (hV : VarietyProperties k) (hMo : ModelProperties k) (hUU : TorusFrameHypotheses.RadiusQuotientIsUnitOverTorsor k)
    (hDescentAtRadiusVariable : RadiusVariableDescent.DescentAtRadiusVariable V (T.X' i).F D.X2.F (fun W J => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V tb (some B.N) (T.X' i) W W J)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i)) (RadiusTorsorTower.IsTorsorEquivariant D V tb) κ tb D.Tt r₀)
    (hAC : MonicPolynomialsHaveRoots V) (hBoundedSeminormsArePullbacks : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ) (hBE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V tb (T.X' i).F) (hr₀ : 0 < r₀)
    {s : IdealSheaf k (T.Kf i)} (hs : IsStableOnCube V tb B T i s) {Y : PointSpace k D.K₂}
    (hY : Y.Nonempty → IsSncDomain D.X2.F (RadiusTorsorTower.IsTorsorEquivariant D V tb) Y) :
    ∃ t, IsStableOnCube V tb B T i t ∧ descent (K := T.Kf i) D.X2.F r₀ Y ⊆ normalizedBlowup (T.X' i).F.X t ∧
      (∀ R ∈ descent (K := T.Kf i) D.X2.F r₀ Y, IsLogRegular (pullback (T.X' i).F.X (T.X' i).F.π) R) ∧
      ∀ J : IdealSheaf k (T.Kf i), (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X J → (∀ R ∈ Y, IsPrincipalAt (pullToExtension (T.X' i).F.X J) R) →
        ∀ R ∈ descent (K := T.Kf i) D.X2.F r₀ Y, IsPrincipalAt (pullback (T.X' i).F.X J) R := by
  rcases Y.eq_empty_or_nonempty with h | h
  · subst h
    rw [descent_empty]
    exact ⟨s, hs, Set.empty_subset _, fun R hR => absurd hR (Set.notMem_empty R),
      fun _ _ _ R hR => absurd hR (Set.notMem_empty R)⟩
  · have hd := hY h
    obtain ⟨hgood, -, ⟨t, ht, hto⟩, hprI⟩ := hDescentAtRadiusVariable hAC hBoundedSeminormsArePullbacks hBE Y hr₀ (isPrincipalAt_boundaryIdeal hB (T.X' i)) D.rad hd
      (isUnitRadiusQuotient_of_domain D hB hV hMo hUU hr₀ hd)
    exact ⟨t, ht.2, hto.1, fun R hR => (hgood R hR).1, hprI⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent.leafDomainConditions_of_principalizationData (hB : ChartAxioms k) (hV : VarietyProperties k) (hMo : ModelProperties k) (hUU : TorusFrameHypotheses.RadiusQuotientIsUnitOverTorsor k) (hCD : TorusFrameHypotheses.ExistsCenterInDescent k)
    (hDescentAtRadiusVariable : RadiusVariableDescent.DescentAtRadiusVariable V (T.X' i).F D.X2.F (fun W J => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V tb (some B.N) (T.X' i) W W J)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V tb (some B.N) (T.X' i)) (RadiusTorsorTower.IsTorsorEquivariant D V tb) κ tb D.Tt r₀)
    (hAC : MonicPolynomialsHaveRoots V) (hBoundedSeminormsArePullbacks : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ) (hBE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints V tb (T.X' i).F) (hr₀ : 0 < r₀) {n : ℕ}
    {s₀ I ψn ψd m₀ : IdealSheaf k (T.Kf i)} {s : Fin n → IdealSheaf k (T.Kf i)} {Dn Dd : ℕ} {a' : ℝ}
    {U₀ : Set (LocalSeminorm k (T.Kf i))} {U : Fin n → Set (LocalSeminorm k (T.Kf i))} {lift : LocalSeminorm k (T.Kf i) → LocalSeminorm k D.K₂}
    (hs₀ : IsStableOnCube V tb B T i s₀) (hI' : IsStableOnCube V tb B T i I) (hs : ∀ l, IsStableOnCube V tb B T i (s l))
    (hlift : ∀ w, (w ∈ U₀ ∨ ∃ l, w ∈ U l) → lift w ∈ D.X2.F.normSphere ∧ (lift w).RestrictsTo w)
    (hExistsRefinedDescentSpaces : ExistsRefinedDescentSpaces D V tb s₀ I ψn ψd m₀ Dn Dd a' U₀ U lift) :
    DescentDomains.ExistsDescentDomainsInLogBlowup V tb B T i n s₀ I ψn ψd Dn Dd a' U₀ U m₀ := by
  haveI : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  haveI : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  obtain ⟨Z0, Z, hZ0d, hZ0p, hZ0c, hZ0t, hZ⟩ := hExistsRefinedDescentSpaces
  obtain ⟨t₀, ht₀, hsub₀, hgood₀, hpr₀⟩ := exists_stableIdeal_descent_forall_principal D V hB hV hMo hUU hDescentAtRadiusVariable hAC hBoundedSeminormsArePullbacks hBE hr₀ hs₀ hZ0d
  choose t ht hsub hgood hpr using fun l => exists_stableIdeal_descent_forall_principal D V hB hV hMo hUU hDescentAtRadiusVariable hAC hBoundedSeminormsArePullbacks hBE hr₀ (hs l) (hZ l).1
  have qI := DescentDomains.idealCondition_of_stableOnTower hI'
  have qs₀ := DescentDomains.idealCondition_of_stableOnTower hs₀
  refine ⟨t₀, t, descent (K := T.Kf i) D.X2.F r₀ Z0, fun l => descent (K := T.Kf i) D.X2.F r₀ (Z l), ht₀, ht,
    hsub₀, hsub, fun R hR => ⟨hgood₀ R hR, hpr₀ I qI (fun R' h => (hZ0p R' h).1) R hR,
      hpr₀ s₀ qs₀ (fun R' h => (hZ0p R' h).2) R hR⟩,
    fun l R hR => ⟨hgood l R hR, hpr l I qI (hZ l).2.1 R hR⟩, fun w hw => ?_, fun w hw hps => ?_,
    fun l => ⟨fun w hw => ?_, fun w hw hlg => ?_⟩⟩
  · obtain ⟨R, hR, hc⟩ := hZ0c w hw
    have hd := hZ0d ⟨R, hR⟩
    exact exists_center_mem_descent D V hB hV hMo hUU hCD hr₀ hd (isOpenSubspace_self hV (isNormalVariety_of_isSncDomain D hV hMo hd)) hd.2.2.2.1
      (hlift w (Or.inl hw)).1 ⟨R, hR, hc⟩ (hlift w (Or.inl hw)).2
  · obtain ⟨O', hO, hOi, ⟨R, hR, hc⟩, m', h1, h2, h3, h4⟩ := hZ0t w hw hps
    have hd := hZ0d ⟨R, hO.1 hR⟩
    obtain ⟨RD, hRD, hcD⟩ := exists_center_mem_descent D V hB hV hMo hUU hCD hr₀ hd hO hOi (hlift w (Or.inl hw)).1
      ⟨R, hR, hc⟩ (hlift w (Or.inl hw)).2
    exact ⟨m', h1, h2, h3, RD, descent_mono D hO.1 hRD, h4.1 hRD, hcD⟩
  · obtain ⟨R, hR, hc⟩ := (hZ l).2.2.1 w hw
    have hd := (hZ l).1 ⟨R, hR⟩
    exact exists_center_mem_descent D V hB hV hMo hUU hCD hr₀ hd (isOpenSubspace_self hV (isNormalVariety_of_isSncDomain D hV hMo hd)) hd.2.2.2.1
      (hlift w (Or.inr ⟨l, hw⟩)).1 ⟨R, hR, hc⟩ (hlift w (Or.inr ⟨l, hw⟩)).2
  · obtain ⟨O', hO, hOl, hOi, R, hR, hc⟩ := (hZ l).2.2.2 w hw hlg
    have hd := hZ0d ⟨R, hO.1 hR⟩
    obtain ⟨RD, hRD, hcD⟩ := exists_center_mem_descent D V hB hV hMo hUU hCD hr₀ hd hO hOi (hlift w (Or.inr ⟨l, hw⟩)).1
      ⟨R, hR, hc⟩ (hlift w (Or.inr ⟨l, hw⟩)).2
    exact ⟨RD, descent_mono D hOl hRD, descent_mono D hO.1 hRD, hcD⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerLeafDescent
