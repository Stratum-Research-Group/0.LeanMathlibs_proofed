import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase boundaryTube)

universe u

section

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ}

def IsMove {F₀ : EquivariantBoundaryVariety Λ K 0} (N? : Option ℕ) {l : ℕ} {t : Fin m → Λ} (X' : FrameOverBase F₀ l K') (P Q : UntiltPoint V Λ K' t)
    (strict : Bool) :
    Prop :=
  P ∈ untiltTube X'.F X'.F.X ∧ Q ∈ untiltTube X'.F X'.F.X ∧
  (match N? with
    | some N => InBall (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom Λ K K') P Q
        (Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N)) strict
    | none => Ideal.span {P.ξ} = Ideal.span {Q.ξ} ∧ ∀ f : K,
        (algebraMap K K' f ∈ P.R ↔ algebraMap K K' f ∈ Q.R) ∧ ∀ hP hQ, SameValueAt P Q (algebraMap K K' f) hP hQ) ∧
  ∀ i, ∃ (vb c : O), IsTiltAt P (X'.v i) vb ∧ IsTiltAt Q (X'.v i) (vb * c) ∧
    (if strict then V.v (c - 1) < 1 else V.v c = 1)

def IsSeminormMove {F₀ : EquivariantBoundaryVariety Λ K 0} (V : PerfectCompleteValuation p O) (t : Fin m → Λ) (N? : Option ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') (w w' : LocalSeminorm Λ K')
    (strict : Bool) : Prop :=
  ∃ P Q : UntiltPoint V Λ K' t, P.LiesOver w ∧ Q.LiesOver w' ∧ IsMove N? X' P Q strict

def IsStableOn {F₀ : EquivariantBoundaryVariety Λ K 0} (V : PerfectCompleteValuation p O) (t : Fin m → Λ) (N? : Option ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K')
    (W U : PointSpace Λ K') (J : IdealSheaf Λ K') : Prop :=
  IsCoherentIdeal W J ∧ X'.F.G.IsHomogeneousIdeal W J ∧ IsCosupportedIn W J (pullback X'.F.X X'.F.π) ∧
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F U, ∀ Q, IsMove N? X' P Q true → untiltIdealNorm W J Q = untiltIdealNorm W J P

def IsEquivariant {F₀ : EquivariantBoundaryVariety Λ K 0} (V : PerfectCompleteValuation p O) (t : Fin m → Λ) (N? : Option ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K')
    (U : PointSpace Λ K') : Prop :=
  (∀ R ∈ U, IsLogRegular (pullback X'.F.X X'.F.π) R) ∧
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F U, ∀ Q, IsMove N? X' P Q true →
    ∃ R ∈ U, HasSameGeometricCenter P Q R ∧ ∀ m ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R, Q.seminorm m = P.seminorm m

def TubeCoveredByUntiltPoints {j : ℕ} (V : PerfectCompleteValuation p O) (t : Fin m → Λ) (F : EquivariantBoundaryVariety Λ K' j) : Prop :=
  ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube F F.X, ∃ P : UntiltPoint V Λ K' t, P.LiesOver w

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
