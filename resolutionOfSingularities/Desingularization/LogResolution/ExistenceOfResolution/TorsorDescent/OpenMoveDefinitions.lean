import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveDefinitions
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.pointAndOpenMoves {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} (N? : Option ℕ) {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') :=
  {Q | Q = P ∨ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.supNormOnOpenMoves {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} (N? : Option ℕ) {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (f : K') : ℝ :=
  sSup ((fun Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K' => Q.seminorm f) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.pointAndOpenMoves N? X' P)
end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SameGeometricCentreOfOpenMove : Prop := (∃ M : Submonoid ℤ, IsLocalization M k) → ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V →
  ∀ (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N? : Option ℕ) (l : ℕ) (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'), F₀.p = p → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ N? →
  ∀ (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K') (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (R : Subalgebra k K'), X'.F.IsAdmissibleIdeal X'.F.X J → P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X →
    R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup X'.F.X J → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R → (∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J Q = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J P) →
    ∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HasSameGeometricCenter P Q R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SupNormMulOnOpenMoves : Prop := (∃ M : Submonoid ℤ, IsLocalization M k) → ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V →
  ∀ (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N? : Option ℕ) (l : ℕ) (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'), F₀.p = p → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ N? →
  ∀ (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K') (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (R : Subalgebra k K'), X'.F.IsAdmissibleIdeal X'.F.X J → P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X →
    R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup X'.F.X J → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R → (∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J Q = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J P) →
    ∀ f ∈ R, ∀ g ∈ R, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.supNormOnOpenMoves N? X' P (f * g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.supNormOnOpenMoves N? X' P f * _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.supNormOnOpenMoves N? X' P g

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ExistsBoundaryElementConstOnOpenMoves : Prop := (∃ M : Submonoid ℤ, IsLocalization M k) → ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V →
  ∀ (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0) (N? : Option ℕ) (l : ℕ) (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'), F₀.p = p → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ N? →
  ∀ (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K') (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (R : Subalgebra k K'), X'.F.IsAdmissibleIdeal X'.F.X J → P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X →
    R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup X'.F.X J → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R → (∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J Q = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J P) →
    ∃ h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π R, 0 < P.seminorm h ∧ ∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → Q.seminorm h = P.seminorm h

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveDefinitions
