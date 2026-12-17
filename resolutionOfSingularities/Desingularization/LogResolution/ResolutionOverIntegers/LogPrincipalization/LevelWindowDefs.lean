import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

def IsCloseToTeichmuller (P : UntiltPoint Vp k K) (m : K) (b : O) : Prop :=
  ∃ h : m ∈ P.R, (untiltFieldNorm Vp P.ξ (P.η ⟨m, h⟩ - algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)
    (Ideal.Quotient.mk _ (WittVector.teichmuller p b))) : ℝ) < (Vp.v b : ℝ)

def InUnitBall (π : IdealSheaf k K) (W : PointSpace k K) (P Q : UntiltPoint Vp k K) : Prop :=
  ∃ R ∈ W, HasSameGeometricCenter P Q R ∧ ∀ m ∈ boundaryMonoid π R, ∃ b : O, b ≠ 0 ∧ IsCloseToTeichmuller P m b ∧ IsCloseToTeichmuller Q m b

def boundaryUntiltPoints {j : ℕ} (F : EquivariantBoundaryVariety k K j) (A : PointSpace k K) : Set (UntiltPoint Vp k K) :=
  {P | P ∈ untiltTube F A ∧ untiltIdealNorm F.X F.π P < 1}

noncomputable def ballSupNorm {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K) (T I : IdealSheaf k K) (P : UntiltPoint Vp k K) : ℝ :=
  sSup {t | ∃ Q, InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id k K) P Q (untiltIdealNorm V T P).toNNReal false ∧
    t = untiltIdealNorm V I Q}
end

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

abbrev MoveRelation (Vp : PerfectCompleteValuation p O) (k K : Type u) [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)] :
    Type u := UntiltPoint Vp k K → UntiltPoint Vp k K → Prop

def IsRadiusMove {j : ℕ} (F : EquivariantBoundaryVariety k K j) (om : MoveRelation Vp k K) (V : PointSpace k K) (T : IdealSheaf k K)
    (P Q : UntiltPoint Vp k K) : Prop :=
  (om P Q ∨ InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id k K) P Q (untiltIdealNorm V T P).toNNReal true) ∧
    Q ∈ boundaryUntiltPoints F V

def IsRadiusStable {j : ℕ} (F : EquivariantBoundaryVariety k K j) (om : MoveRelation Vp k K) (V : PointSpace k K) (T : IdealSheaf k K) (A : PointSpace k K)
    (J : IdealSheaf k K) : Prop :=
  IsCoherentIdeal A J ∧ F.G.IsHomogeneousIdeal A J ∧ IsCosupportedIn A J (pullback F.X F.π) ∧
      ∀ P ∈ boundaryUntiltPoints (Vp := Vp) F A, ∀ Q, IsRadiusMove F om V T P Q → untiltIdealNorm A J Q = untiltIdealNorm A J P

def levelIdeal (π aa bb : IdealSheaf k K) (u v : ℕ) : IdealSheaf k K := idealAdd (idealPow aa v) (idealMul (idealPow bb v) (idealPow π u))

def IsInvertibleMonomialIdeal {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K) (J : IdealSheaf k K) : Prop :=
  IsCoherentIdeal V J ∧ F.G.IsHomogeneousIdeal V J ∧ ∀ R ∈ V, ∃ m ∈ boundaryMonoid (pullback F.X F.π) R, J R = spanIn R {m}

def IsConstOnUnitBall {j : ℕ} (F : EquivariantBoundaryVariety k K j) (W A : PointSpace k K) (J : IdealSheaf k K) (P : UntiltPoint Vp k K) : Prop :=
  ∀ Q, InUnitBall (pullback F.X F.π) W P Q → untiltIdealNorm A J Q = untiltIdealNorm A J P
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
