import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.pointAndOpenMoves {F₀ : EquivariantBoundaryVariety k K 0} (N? : Option ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') (P : UntiltPoint V k K' t) : Set (UntiltPoint V k K' t) :=
  {Q | Q = P ∨ IsMove N? X' P Q true}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.supNormOnOpenMoves {F₀ : EquivariantBoundaryVariety k K 0} (N? : Option ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') (P : UntiltPoint V k K' t) (f : K') : ℝ :=
  sSup ((fun Q : UntiltPoint V k K' t => Q.seminorm f) '' pointAndOpenMoves N? X' P)
end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameGeometricCenterOfOpenMove [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (J : IdealSheaf k K') (P : UntiltPoint V k K' t) (R : Subalgebra k K'), X'.F.IsAdmissibleIdeal X'.F.X J → P ∈ untiltTube X'.F X'.F.X →
    R ∈ normalizedBlowup X'.F.X J → IsCenter P R → (∀ Q, IsMove N? X' P Q true → untiltIdealNorm X'.F.X J Q = untiltIdealNorm X'.F.X J P) →
    ∀ Q, IsMove N? X' P Q true → HasSameGeometricCenter P Q R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormMulOnOpenMoves [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (J : IdealSheaf k K') (P : UntiltPoint V k K' t) (R : Subalgebra k K'), X'.F.IsAdmissibleIdeal X'.F.X J → P ∈ untiltTube X'.F X'.F.X →
    R ∈ normalizedBlowup X'.F.X J → IsCenter P R → (∀ Q, IsMove N? X' P Q true → untiltIdealNorm X'.F.X J Q = untiltIdealNorm X'.F.X J P) →
    ∀ f ∈ R, ∀ g ∈ R, supNormOnOpenMoves N? X' P (f * g) = supNormOnOpenMoves N? X' P f * supNormOnOpenMoves N? X' P g

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ExistsBoundaryElementConstOnOpenMoves [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (J : IdealSheaf k K') (P : UntiltPoint V k K' t) (R : Subalgebra k K'), X'.F.IsAdmissibleIdeal X'.F.X J → P ∈ untiltTube X'.F X'.F.X →
    R ∈ normalizedBlowup X'.F.X J → IsCenter P R → (∀ Q, IsMove N? X' P Q true → untiltIdealNorm X'.F.X J Q = untiltIdealNorm X'.F.X J P) →
    ∃ h ∈ pullback X'.F.X X'.F.π R, 0 < P.seminorm h ∧ ∀ Q, IsMove N? X' P Q true → Q.seminorm h = P.seminorm h

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemmaOnOpenMoves [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (J : IdealSheaf k K') (P : UntiltPoint V k K' t) (R : Subalgebra k K'), X'.F.IsAdmissibleIdeal X'.F.X J → P ∈ untiltTube X'.F X'.F.X →
    R ∈ normalizedBlowup X'.F.X J → IsCenter P R → (∀ Q, IsMove N? X' P Q true → untiltIdealNorm X'.F.X J Q = untiltIdealNorm X'.F.X J P) →
    ∀ f ∈ R, 0 < P.seminorm f → (∀ Q, IsMove N? X' P Q true → Q.seminorm f = P.seminorm f) →
    ∀ Q, IsMove N? X' P Q true → ∀ (hP : f ∈ P.R) (hQ : f ∈ Q.R), ∃ c : O, c ≠ 0 ∧
      untiltFieldNorm V P.ξ (P.η ⟨f, hP⟩ - algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) < V.v c ∧
      untiltFieldNorm V Q.ξ (Q.η ⟨f, hQ⟩ - algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) < V.v c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MemOpenUnitBallOfSncCenter [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (J : IdealSheaf k K') (U : PointSpace k K'), X'.F.IsAdmissibleIdeal X'.F.X J → IsOpenSubspace U (normalizedBlowup X'.F.X J) →
    (∀ R ∈ U, IsStrictNormalCrossingsPrincipal (pullback X'.F.X X'.F.π) R) →
    ∀ (P Q : UntiltPoint V k K' t) (R : Subalgebra k K'), P ∈ untiltTube (V := V) (t := t) X'.F U → Q ∈ untiltTube (V := V) (t := t) X'.F X'.F.X → R ∈ U →
    InIntrinsicUnitBall (pullback X'.F.X X'.F.π) R P Q →
    InBall (p := p) (π := pullback X'.F.X X'.F.π) (U := U) (AlgHom.id k K') P Q 1 true

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
