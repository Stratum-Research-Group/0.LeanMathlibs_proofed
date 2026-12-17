import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.LevelZeroFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BoundaryTubeRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundedNonarchAbsValue
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RestrictedModIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BaseRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.ExtensionFieldTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeTowerRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltFieldNormSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereCompactness
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianConstancyConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace SubfieldRestriction

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals 

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (BoundaryContainsParameters B.F tt)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SubfieldRestriction.baseEmbedding_algebraMap : ∀ (n : ℕ) (x : K), baseEmbedding T n (algebraMap K (T.Kf 0) x) = algebraMap K (T.Kf n) x
  | 0, _ => rfl
  | n + 1, x => by
    show algebraMap (T.Kf n) (T.Kf (n+1)) (baseEmbedding T n (algebraMap K (T.Kf 0) x)) = _
    rw [baseEmbedding_algebraMap n x, ← IsScalarTower.algebraMap_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SubfieldRestriction.restrictToBase_toFun : ∀ (n : ℕ) (g : LocalSeminorm k (T.Kf n)) (f : T.Kf 0), (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.restrictToBase T n g).v f = g.v (baseEmbedding T n f)
  | 0, _, _ => rfl
  | n + 1, g, f => by
    show (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.restrictToBase T n (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf n) g)).v f = _
    rw [restrictToBase_toFun n]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SubfieldRestriction.mem_point_restrictToBase_iff : ∀ (n : ℕ) (g : LocalSeminorm k (T.Kf n)) (f : T.Kf 0), f ∈ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.restrictToBase T n g).R ↔ baseEmbedding T n f ∈ g.R
  | 0, _, _ => Iff.rfl
  | n + 1, g, f => by
    show f ∈ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.restrictToBase T n (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf n) g)).R ↔ _
    rw [mem_point_restrictToBase_iff n]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.mem_comapBase

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SubfieldRestriction.restrictToSubfield_restrictToBase (n : ℕ) (g : LocalSeminorm k (T.Kf n)) :
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := K) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.restrictToBase T n g) = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := K) g := by
  apply Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.localSeminorm_ext
  · ext x
    rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.restrictToSubfield_point, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.restrictToSubfield_point, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.mem_comapBase, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.mem_comapBase, mem_point_restrictToBase_iff, baseEmbedding_algebraMap]
  · funext x
    rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.restrictToSubfield_apply, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.restrictToSubfield_apply, restrictToBase_toFun, baseEmbedding_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SubfieldRestriction.restrictToSubfield_eq_of_restrictsTo {K' : Type u} [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    {w' : LocalSeminorm k K'} {w : LocalSeminorm k K} (h : w'.RestrictsTo w) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := K) w' = w :=
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.localSeminorm_ext h.1.symm (funext fun f => (h.2 f).symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SubfieldRestriction.restrictsTo_restrictToSubfield {K' : Type u} [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    (w' : LocalSeminorm k K') : w'.RestrictsTo (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := K) w') := ⟨rfl, fun _ => rfl⟩

end

end SubfieldRestriction

namespace SubfieldRestriction

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals 
section
variable {k : Type u} [CommRing k] [IsDomain k] [IsLocalRing k] [IsNoetherianRing k] [CharZero k] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (BoundaryContainsParameters B.F tt)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SubfieldRestriction.mem_boundaryTube_of_mem_normSphere {K' : Type u} [Field K'] [Algebra k K'] {j : ℕ} {F : EquivariantBoundaryVariety k K' j} {x : LocalSeminorm k K'}
    (hx : x ∈ F.normSphere) : x ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube F F.X :=
  ⟨hx.1, by rw [hx.2]; exact Real.exp_lt_one_iff.mpr (by norm_num)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SubfieldRestriction.faithfulSMul_field [FaithfulSMul k K] (i : ℕ) : FaithfulSMul k (T.Kf i) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K (T.Kf i)]
  exact (algebraMap K (T.Kf i)).injective.comp ((faithfulSMul_iff_algebraMap_injective k K).1 inferInstance)

end

end SubfieldRestriction

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
