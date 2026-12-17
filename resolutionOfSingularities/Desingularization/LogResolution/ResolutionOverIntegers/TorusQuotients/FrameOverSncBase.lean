import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def prodAffineSpace (X : PointSpace k K) {l : ℕ} (v : Fin l → K') : PointSpace k K' :=
  {R' | ∃ A, IsNormalAffineChart A ∧ spec A ⊆ X ∧ R' ∈ spec (Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ Set.range v))}

def productBoundaryIdeal (X : PointSpace k K) (π : IdealSheaf k K) {l : ℕ} (v : Fin l → K') : IdealSheaf k K' := fun R' =>
  spanIn R' {f | ∃ g ∈ pullToExtension X π R', f = g * ∏ i, v i}

structure SncBase (k K : Type u) [CommRing k] [Field K] [Algebra k K] where
  F : EquivariantBoundaryVariety k K 0
  N : ℕ
  N_pos : 1 ≤ N
  snc : ∀ R ∈ F.X, IsStrictNormalCrossingsPrincipal F.π R

structure FrameOverBase (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (K' : Type u) [Field K'] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] where
  F : EquivariantBoundaryVariety k K' l
  v : Fin l → K'
  indep : AlgebraicIndependent K v
  gen : IntermediateField.adjoin K (Set.range v) = ⊤
  deg0 : ∀ f : K, algebraMap K K' f ∈ F.G.pc 0
  degv : ∀ i, v i ∈ F.G.pc (Pi.single i 1)
  piEq : ∀ R' ∈ F.X, F.π R' = pullToExtension F₀.X F₀.π R'
  pEq : F.p = F₀.p
  cond : ℝ → (Fin l → ℝ) → Prop
  tube : ∀ w' : LocalSeminorm k K', w' ∈ F.tube F.X ↔ w'.R ∈ F.X ∧
    ∃ w : LocalSeminorm k K, w'.RestrictsTo w ∧ w ∈ F₀.tube F₀.X ∧ cond (idealNorm F₀.X F₀.π w) (fun i => w'.v (v i))
  vpos : ∀ (a : ℝ) (r : Fin l → ℝ), 0 < a → cond a r → ∀ i, 0 < r i
  good : ∀ R' ∈ F.X, IsLogRegular F.π R'
  exists_isOpenSubspace_normalizedBlowup : ∃ I, IsCoherentIdeal (prodAffineSpace F₀.X v) I ∧ F.G.IsHomogeneousIdeal (prodAffineSpace F₀.X v) I ∧
    (∀ R' ∈ prodAffineSpace F₀.X v, IsMonomialIdealAt (productBoundaryIdeal F₀.X F₀.π v) I R') ∧ IsOpenSubspace F.X (normalizedBlowup (prodAffineSpace F₀.X v) I)
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

def IsMove {F₀ : EquivariantBoundaryVariety k K 0} (N? : Option ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') (P Q : UntiltPoint V k K') (strict : Bool) :
    Prop :=
  P ∈ untiltTube X'.F X'.F.X ∧ Q ∈ untiltTube X'.F X'.F.X ∧
  (match N? with
    | some N => InBall (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom k K K') P Q
        (Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N)) strict
    | none => Ideal.span {P.ξ} = Ideal.span {Q.ξ} ∧ ∀ f : K,
        (algebraMap K K' f ∈ P.R ↔ algebraMap K K' f ∈ Q.R) ∧ ∀ hP hQ, SameValueAt P Q (algebraMap K K' f) hP hQ) ∧
  ∀ i, ∃ (vb c : O), IsTiltOfValue P (X'.v i) vb ∧ IsTiltOfValue Q (X'.v i) (vb * c) ∧
    (if strict then V.v (c - 1) < 1 else V.v c = 1)

def IsStableOn {F₀ : EquivariantBoundaryVariety k K 0} (V : PerfectCompleteValuation p O) (N? : Option ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K')
    (W U : PointSpace k K') (J : IdealSheaf k K') : Prop :=
  IsCoherentIdeal W J ∧ X'.F.G.IsHomogeneousIdeal W J ∧ IsCosupportedIn W J (pullback X'.F.X X'.F.π) ∧
  ∀ P ∈ untiltTube (V := V) X'.F U, ∀ Q, IsMove N? X' P Q true → untiltIdealNorm W J Q = untiltIdealNorm W J P

def TubeCoveredByUntiltPoints {j : ℕ} (V : PerfectCompleteValuation p O) (F : EquivariantBoundaryVariety k K' j) : Prop :=
  ∀ w ∈ boundaryTube F F.X, ∃ P : UntiltPoint V k K', P.LiesOver w
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
