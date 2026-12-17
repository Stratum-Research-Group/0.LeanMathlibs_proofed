import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorsorPullback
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
  {nb : ℕ} {tb : Fin nb → k} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.faithfulSMul_extensionField : FaithfulSMul k D.K₂ := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K D.K₂]
  exact (algebraMap K D.K₂).injective.comp (FaithfulSMul.algebraMap_injective k K)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.faithfulSMul_field (T : CubeTower B.F) (i : ℕ) : FaithfulSMul k (T.Kf i) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K (T.Kf i)]
  exact (algebraMap K (T.Kf i)).injective.comp (FaithfulSMul.algebraMap_injective k K)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.over_space_of_isOpenSubspace {W Wm : PointSpace k D.K₂} (hWm : D.X2.F.IsBlowupModel Wm) (hWo : IsOpenSubspace W Wm) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W D.X2.F.X := by
  have := faithfulSMul_extensionField D
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_of_subset hWo.1) ((ModelAxioms.modelProperties k).var hWm).2.2.1.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.towerLevel_self_of_radiusTorsorHypothesis {I : IdealSheaf k (T.Kf i)}
    (hStableOnEquivariant : ∀ W : PointSpace k D.K₂, (∃ Wm, D.X2.F.IsBlowupModel Wm ∧ IsOpenSubspace W Wm) → D.X2.F.G.IsCoveredByHomogeneousCharts W → RadiusTorsorTower.IsTorsorEquivariant D V tb W →
      RadiusTorsorTower.IsTorsorStableOn D V tb W (pullback W (RadiusTorsorTower.pullToTorsor D I)))
    (hπ : ∀ R ∈ (T.X' i).F.X, IsPrincipalAt (T.X' i).F.π R) (hr : 0 < r₀) {W : PointSpace k D.K₂}
    (hW : WindowHypotheses (p := p) D.X2.F (RadiusTorsorTower.IsTorsorEquivariant D V tb) W (principalIdeal D.Tt) r₀) : RadiusTorsorTower.IsTowerLevel D V tb I W W := by
  have := faithfulSMul_extensionField D
  obtain ⟨Wm, hWm, hWo⟩ := hW.1
  refine ⟨fun R hR => ⟨R, hR, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_refl R⟩, radiusTorsorHypothesis_pullback_self hW, ?_, hStableOnEquivariant W hW.1 hW.2.2.1 hW.2.2.2.1⟩
  have := faithfulSMul_field T i
  exact TorsorPullbackAxioms.uu (k := k) (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀ W hr D.rad hπ (over_space_of_isOpenSubspace D hWm hWo)
    (fun R hR => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TowerBlowupStep.isLocalSubalgebra_of_isOpenSubspace hWo hR)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.isPrincipalAt_pullback_of_over_radiusTorsor (hπ : ∀ R ∈ (T.X' i).F.X, IsPrincipalAt (T.X' i).F.π R) (hr : 0 < r₀) {ψ : IdealSheaf k (T.Kf i)}
    (hψ : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X ψ) {Vb : PointSpace k (T.Kf i)} (hVd : IsSncDomain (T.X' i).F (fun _ => True) Vb)
    (hP : ∀ R ∈ Vb, IsPrincipalAt (pullback (T.X' i).F.X ψ) R) {W Wm : PointSpace k D.K₂} (hWm : D.X2.F.IsBlowupModel Wm)
    (hWo : IsOpenSubspace W Wm) (hov : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W (radiusTorsor (T.X' i).F Vb r₀ D.Tt)) :
    ∀ R ∈ W, IsPrincipalAt (pullback D.X2.F.X (RadiusTorsorTower.pullToTorsor D ψ)) R := by
  have := faithfulSMul_extensionField D
  have := faithfulSMul_field T i
  intro R hR
  obtain ⟨RV, hRV, hd⟩ := TorusFrameHypotheses.exists_dominates_of_over_radiusTorsor (TorsorPullbackAxioms.tov (k := k)) hr D.rad hπ hVd hov R hR
  obtain ⟨Wb, hWb, hVbo⟩ := hVd.1
  obtain ⟨R₁, hR₁, hd1⟩ := ((ModelAxioms.modelProperties k).var hWb).2.2.1.1 RV (hVbo.1 hRV)
  obtain ⟨g, hg⟩ := hP RV hRV
  have hlocR : IsLocalSubalgebra R := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TowerBlowupStep.isLocalSubalgebra_of_isOpenSubspace hWo hR
  have e := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.pullToExtension_eq_spanIn_singleton_of_pullback (ModelAxioms.varietyProperties k) (ModelAxioms.idealSheafProperties k) (T.X' i).F.var
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isLocalSubalgebra_comapBase hlocR) hR₁ hd1
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TowerBlowupStep.isLocalSubalgebra_of_isOpenSubspace hVbo hRV) hd hg
  have h2 := (TorsorPullbackAxioms.pq (k := k) (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀ ψ D.rad hπ hr hψ).2 R hlocR
    (over_space_of_isOpenSubspace D hWm hWo R hR)
  exact ⟨_, h2.trans e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel.RegularLogResolutionOfTorsor.towerLevel_empty {I : IdealSheaf k (T.Kf i)}
    (hStableOnEquivariant : ∀ W : PointSpace k D.K₂, (∃ Wm, D.X2.F.IsBlowupModel Wm ∧ IsOpenSubspace W Wm) → D.X2.F.G.IsCoveredByHomogeneousCharts W → RadiusTorsorTower.IsTorsorEquivariant D V tb W →
      RadiusTorsorTower.IsTorsorStableOn D V tb W (pullback W (RadiusTorsorTower.pullToTorsor D I)))
    (hQP : Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections D.X2.F)) (_htr : StablePrincipalization.RadiusExponentLargeEnough p D.X2.F r₀) :
    RadiusTorsorTower.IsTowerLevel D V tb I ∅ ∅ := by
  have := faithfulSMul_extensionField D
  have hmod : ∃ Wm, D.X2.F.IsBlowupModel Wm ∧ IsOpenSubspace (∅ : PointSpace k D.K₂) Wm :=
    ⟨D.X2.F.X, ((ModelAxioms.modelProperties k).self D.X2.F).1, isOpenSubspace_empty _⟩
  have heqv : RadiusTorsorTower.IsTorsorEquivariant D V tb ∅ := ⟨fun R hR => absurd hR (Set.notMem_empty R), fun P hP => by
    obtain ⟨-, -, ⟨R, hR, -⟩, -⟩ := hP; exact absurd hR (Set.notMem_empty R)⟩
  refine ⟨fun R hR => absurd hR (Set.notMem_empty R), ⟨hmod, fun R hR => absurd hR (Set.notMem_empty R),
    fun R hR => absurd hR (Set.notMem_empty R), heqv, hQP, ⟨isCoherentIdeal_empty _, isHomogeneousIdeal_empty _ _,
      fun R hR => absurd hR (Set.notMem_empty R)⟩, fun R hR => absurd hR (Set.notMem_empty R),
      fun R hR => absurd hR (Set.notMem_empty R)⟩,
    fun R hR => absurd hR (Set.notMem_empty R), hStableOnEquivariant ∅ hmod (fun R hR => absurd hR (Set.notMem_empty R)) heqv⟩
end

end RegularLogResolutionOfTorsor
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorAtLevel
