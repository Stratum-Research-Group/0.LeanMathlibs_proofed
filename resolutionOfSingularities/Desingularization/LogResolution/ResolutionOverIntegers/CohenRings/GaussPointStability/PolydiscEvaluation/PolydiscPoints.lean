import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartRingPolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveUnitTwist
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.AmbientToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LaurentPolydiscGaussNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase toricChart)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def toExtensionField {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) (a : c.A) : K' :=
  algebraMap K K' (a : K)

noncomputable def boundaryMonomial {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) : c.A := ∏ i, c.xA i ^ c.C.α i

noncomputable def laurentSubalgebra {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') : Subalgebra k K' :=
  Algebra.adjoin k (Set.range (toExtensionField (K' := K') c) ∪ {(toExtensionField (K' := K') c (boundaryMonomial c))⁻¹} ∪ Set.range v ∪
    Set.range (fun i => (v i)⁻¹))

noncomputable def evalLaurent {n l : ℕ} (F : LaurentPowerSeries p O n l) (q : PolydiscPoint p O n l) : WittVector p O :=
  F.sum fun J g => q.2.1 g * ((∏ i, (Units.map (WittVector.teichmuller p) (q.2.2 i)) ^ (J i) :
    (WittVector p O)ˣ) : WittVector p O)

def InClosedPolydisc (V : PerfectCompleteValuation p O) {n l : ℕ} (ρ : O) (q : PolydiscPoint p O n l) : Prop :=
  IsOpenUnitBallPoint V q.1 q.2.1 ∧ ballRadius V q.1 ≤ V.v ρ

def IsEvalAt (V : PerfectCompleteValuation p O) {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U)
    (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) {l : ℕ} (vb : Fin l → O) (v : Fin l → K')
    (q : PolydiscPoint p O c.n l) (ξ : WittVector p O) (e : laurentSubalgebra (k := k) c v →+* UntiltField V ξ) : Prop :=
  (∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → ∀ hs : toExtensionField c a ∈ laurentSubalgebra (k := k) c v,
    e ⟨_, hs⟩ = algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (q.2.1 (J s)))) ∧
  ∀ (i : Fin l) (hi : v i ∈ laurentSubalgebra (k := k) c v),
    e ⟨_, hi⟩ = algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p (vb i * q.2.2 i)))

variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

def IsPolydiscPointOf {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U)
    (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) (π₀ : O) (h : MvPowerSeries (Fin c.n) (WittVector p O))
    {l : ℕ} (vb : Fin l → O) (v : Fin l → K') (Q : UntiltPoint V k K' t) (q : PolydiscPoint p O c.n l) : Prop :=
  Ideal.span {q.2.1 (distinguishedPowerSeries π₀ h)} = Ideal.span {Q.ξ} ∧
  (∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → ∃ hQ : toExtensionField c a ∈ Q.R,
    Q.η ⟨_, hQ⟩ = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (q.2.1 (J s)))) ∧
  ∀ i, IsTiltAt Q (v i) (vb i * (q.2.2 i : O))

structure PolydiscData (V : PerfectCompleteValuation p O) (F₀ : EquivariantBoundaryVariety k K 0) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') (P : UntiltPoint V k K' t) where
  c : ZariskiChart p F₀.π F₀.X
  j : c.S →+* WittVector p O
  τ : Fin c.n → O
  lift : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ
  J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)
  isFormalExpansionMap : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C j J
  h : MvPowerSeries (Fin c.n) (WittVector p O)
  phi : J (c.C.definingEquation p) = distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) h
  vb : Fin l → O
  tilt : ∀ i, IsTiltAt P (X'.v i) (vb i)
  vne : ∀ i, P.seminorm (X'.v i) ≠ 0
  ρ : O
  ρval : V.v ρ = V.v (∏ i, τ i ^ c.C.α i) ^ N
  E : Finset K'
  mono : ∀ χ ∈ E, IsLaurentMonomial c X'.v χ
  chart : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (toricChart c.A (E : Set K'))
  inv : X'.F.G.IsHomogeneous (toricChart c.A (E : Set K'))
  f : K'
  fT : f ∈ toricChart c.A (E : Set K')
  fhom : ∃ d, f ∈ X'.F.G.pc d
  fP : P.seminorm f = 1
  spec_le : ∀ R ∈ spec (toricChart c.A (E : Set K')), IsUnitIn R f → R ∈ X'.F.X
  cen : ∀ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q false → ∀ R ∈ X'.F.X, IsCenter Q R →
    R ∈ spec (toricChart c.A (E : Set K'))

noncomputable def PolydiscData.tiltUniformizer {F₀ : EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀ l K'}
    {P : UntiltPoint V k K' t} (S : PolydiscData V F₀ N X' P) : O := ∏ i, S.τ i ^ S.c.C.α i

def PolydiscData.chartRing {F₀ : EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀ l K'}
    {P : UntiltPoint V k K' t} (S : PolydiscData V F₀ N X' P) : Subalgebra k K' := toricChart S.c.A (S.E : Set K')

def IsLaurentRepresentation {F₀ : EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀ l K'} {P : UntiltPoint V k K' t}
    (S : PolydiscData V F₀ N X' P) (E : K' → LaurentPowerSeries p O S.c.n l) : Prop :=
  ∀ a ∈ S.chartRing, ∀ (hL : a ∈ laurentSubalgebra (k := k) S.c X'.v) (q : PolydiscPoint p O S.c.n l), IsOpenUnitBallPoint V q.1 q.2.1 →
    ∀ ξ : WittVector p O, IsDistinguished V ξ → q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {ξ} →
    ∀ e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ, IsEvalAt V S.c S.J S.vb X'.v q ξ e →
      e ⟨a, hL⟩ = algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (evalLaurent (E a) q))
end

variable (k : Type u) [CommRing k]

def TubePointsHaveSetup [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X,
    Nonempty (PolydiscData V F₀.toEquivariantBoundaryVariety N X' P)

def ExistsEvalAtPolydiscPoint [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X,
    ∀ (S : PolydiscData V F₀.toEquivariantBoundaryVariety N X' P) (q : PolydiscPoint p O S.c.n l), IsOpenUnitBallPoint V q.1 q.2.1 →
      ∀ ξ : WittVector p O, IsDistinguished V ξ → q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {ξ} →
        ∃ e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ, IsEvalAt V S.c S.J S.vb X'.v q ξ e

def ChartRingLeLaurentSubalgebra [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X,
    ∀ S : PolydiscData V F₀.toEquivariantBoundaryVariety N X' P, S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v

def ExistsLaurentRepresentation [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X,
    ∀ S : PolydiscData V F₀.toEquivariantBoundaryVariety N X' P, ∃ E : K' → LaurentPowerSeries p O S.c.n l, IsLaurentRepresentation S E

def GaussNormNeZeroOfNeZero [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X,
    ∀ (S : PolydiscData V F₀.toEquivariantBoundaryVariety N X' P) (E : K' → LaurentPowerSeries p O S.c.n l), IsLaurentRepresentation S E →
      ∀ a ∈ S.chartRing, a ≠ 0 → laurentGaussNorm V S.tiltUniformizer S.ρ S.h (E a) ≠ 0

def ClosedMoveIsPolydiscPoint [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X,
    ∀ (S : PolydiscData V F₀.toEquivariantBoundaryVariety N X' P) (Q : UntiltPoint V k K' t), IsMove (some N) X' P Q false →
      ∃ q : PolydiscPoint p O S.c.n l, InClosedPolydisc V S.ρ q ∧ IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Q q

def PolydiscPointIsClosedMove [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X,
    ∀ (S : PolydiscData V F₀.toEquivariantBoundaryVariety N X' P) (q : PolydiscPoint p O S.c.n l), InClosedPolydisc V S.ρ q →
      ∀ ξ : WittVector p O, IsDistinguished V ξ → Ideal.span {q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h)} = Ideal.span {ξ} →
      ∀ e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ, IsEvalAt V S.c S.J S.vb X'.v q ξ e →
        ∃ Q : UntiltPoint V k K' t, Q.ξ = ξ ∧ IsMove (some N) X' P Q false ∧ IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Q q ∧
          S.chartRing ≤ Q.R ∧
          (∀ e' : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V Q.ξ, IsEvalAt V S.c S.J S.vb X'.v q Q.ξ e' →
            ∀ a ∈ S.chartRing, ∀ (hQ : a ∈ Q.R) (hL : a ∈ laurentSubalgebra (k := k) S.c X'.v), Q.η ⟨a, hQ⟩ = e' ⟨a, hL⟩) ∧
          ((∀ a ∈ S.chartRing, ∀ hL : a ∈ laurentSubalgebra (k := k) S.c X'.v, e ⟨a, hL⟩ = 0 → a = 0) → Q.R = ⊤) ∧
          (ballRadius V q.1 < V.v S.ρ → (∀ i, V.v ((q.2.2 i : O) - 1) < 1) → IsMove (some N) X' P Q true)

def NormEqOneOnOpenPolydisc [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X,
    ∀ (S : PolydiscData V F₀.toEquivariantBoundaryVariety N X' P) (q : PolydiscPoint p O S.c.n l), IsOpenUnitBallPoint V q.1 q.2.1 →
      ∀ ξ : WittVector p O, IsDistinguished V ξ → q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {ξ} →
      ∀ e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ, IsEvalAt V S.c S.J S.vb X'.v q ξ e →
        ∀ hf : S.f ∈ laurentSubalgebra (k := k) S.c X'.v, untiltFieldNorm V ξ (e ⟨S.f, hf⟩) = 1

def RegularFunctionsHaveUniformDenominators [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X,
    ∀ (S : PolydiscData V F₀.toEquivariantBoundaryVariety N X' P) (f : K'), IsRegularOnClosedMoves V N X' P f →
      ∃ a ∈ S.chartRing, ∃ s ∈ S.chartRing, s ≠ 0 ∧ f * s = a ∧ ∀ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q false → Q.seminorm s = 1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
