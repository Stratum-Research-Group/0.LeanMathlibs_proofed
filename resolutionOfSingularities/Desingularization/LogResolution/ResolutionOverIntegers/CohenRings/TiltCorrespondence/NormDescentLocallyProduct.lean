import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.LocalProductDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap (V : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (κ : Type u) [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ →
  ∀ (K Kh : Type u) [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh] [IsScalarTower Λ K Kh]
    [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] (jj jj' : ℕ) (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh jj')
    (O' : PointSpace Λ K) (J : IdealSheaf Λ Kh) (φ' : (Fin jj → ℤ) →+ (Fin jj' → ℤ)),
    F.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t →
    Function.Injective φ' → (∀ (l : Fin jj → ℤ) (x : K), x ∈ F.G.pc l → algebraMap K Kh x ∈ Fh.G.pc (φ' l)) →
    F.G.IsCoveredByHomogeneousCharts O' →
    IsSurjectiveOnLocalRings F.X Fh.X → Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsZariskiLocallyProduct F.X Fh.X → Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasGenericFibers F.X Fh.X →
    (∀ R' ∈ Fh.X, pullback Fh.X Fh.π R' = pullToExtension F.X (pullback F.X F.π) R') →
    IsOpenSubspace O' F.X →
    IsCoherentIdeal {R' | R' ∈ Fh.X ∧ ∃ R ∈ O', Dominates (comapBase R') R} J →
    Fh.G.IsHomogeneousIdeal {R' | R' ∈ Fh.X ∧ ∃ R ∈ O', Dominates (comapBase R') R} J →
    IsCosupportedIn {R' | R' ∈ Fh.X ∧ ∃ R ∈ O', Dominates (comapBase R') R} J (pullback Fh.X Fh.π) →
    (∀ (P : UntiltPoint V Λ K t) (Ph Ph' : UntiltPoint V Λ Kh t) (R' : Subalgebra Λ Kh) (w w' : LocalSeminorm Λ Kh), IsImageUntiltPoint P Ph → IsImageUntiltPoint P Ph' →
      R' ∈ Fh.X → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter Ph Ph' R' → Ph.LiesOver w → Ph'.LiesOver w' →
      w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh {R' | R' ∈ Fh.X ∧ ∃ R ∈ O', Dominates (comapBase R') R} → idealNorm Fh.X J w = idealNorm Fh.X J w') →
    ∃ J₀ : IdealSheaf Λ K, IsCoherentIdeal O' J₀ ∧ F.G.IsHomogeneousIdeal O' J₀ ∧ IsCosupportedIn O' J₀ (pullback F.X F.π) ∧
      ∀ (P : UntiltPoint V Λ K t) (Ph : UntiltPoint V Λ Kh t) (w : LocalSeminorm Λ K) (wh : LocalSeminorm Λ Kh), IsImageUntiltPoint P Ph → P.LiesOver w → Ph.LiesOver wh →
        w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F O' → wh ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh {R' | R' ∈ Fh.X ∧ ∃ R ∈ O', Dominates (comapBase R') R} →
        idealNorm Fh.X J wh = idealNorm O' J₀ w

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
