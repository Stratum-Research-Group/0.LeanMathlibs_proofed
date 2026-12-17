import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ} {t : Fin m → k}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.supIdealNormOnMoves {F₀ : EquivariantBoundaryVariety k K 0} (V : PerfectCompleteValuation p O) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀ l K') (J : IdealSheaf k K')
    (P : UntiltPoint V k K' t) (strict : Bool) : ℝ :=
  sSup {r | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q strict ∧ r = untiltIdealNorm X'.F.X J Q}
end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.StableNormLocallyHomogeneousMax [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ J : IdealSheaf k K', X'.F.IsAdmissibleIdeal X'.F.X J → ∀ R ∈ X'.F.X, (1 : K') ∉ pullback X'.F.X X'.F.π R →
    ∃ Ach, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ X'.F.G.IsHomogeneous Ach ∧ R ∈ spec Ach ∧ spec Ach ⊆ X'.F.X ∧ ∃ (d : ℕ) (T : Finset K'), 0 < d ∧
      (∀ f ∈ T, f ∈ Ach ∧ ∃ e, f ∈ X'.F.G.pc e) ∧
      IsCosupportedIn (spec Ach) (fun R' => spanIn R' (T : Set K')) (pullback X'.F.X X'.F.π) ∧
      ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F (spec Ach), supIdealNormOverClosedMoves V t N X' J w ^ d = ⨆ f ∈ T, w.v f

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.ExistsHomogeneousIdealOfLocallyHomogeneousRoot : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (jj : ℕ) (F : EquivariantBoundaryVariety k K jj)
  (G : LocalSeminorm k K → ℝ) (J : IdealSheaf k K) (d : ℕ), 0 < d → IsCoherentIdeal F.X J → IsCosupportedIn F.X J (pullback F.X F.π) →
  (∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F F.X, 0 < G w) → (∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F F.X, G w ^ d = idealNorm F.X J w) →
  (∀ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R → ∃ Ach, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ F.G.IsHomogeneous Ach ∧ R ∈ spec Ach ∧ spec Ach ⊆ F.X ∧
    ∃ (d' : ℕ) (T : Finset K), 0 < d' ∧ (∀ f ∈ T, f ∈ Ach ∧ ∃ e, f ∈ F.G.pc e) ∧
      ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach), G w ^ d' = ⨆ f ∈ T, w.v f) →
  ∃ (e : ℕ) (J' : IdealSheaf k K), 0 < e ∧ F.IsAdmissibleIdeal F.X J' ∧ ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F F.X, G w ^ e = idealNorm F.X J' w

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.ClosedMoveIffOfOpenMove [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ P Q : UntiltPoint V k K' t, IsMove (some N) X' P Q true → ∀ R : UntiltPoint V k K' t,
    (IsMove (some N) X' Q R false ↔ IsMove (some N) X' P R false)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.StableNormEqClosedMoveSup [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ J : IdealSheaf k K', X'.F.IsAdmissibleIdeal X'.F.X J → ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X, ∀ P : UntiltPoint V k K' t, P.LiesOver w →
    supIdealNormOverClosedMoves V t N X' J w = supIdealNormOnMoves V N X' J P false

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.ClosedMoveSupEqOpenMoveSup [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ J : IdealSheaf k K', X'.F.IsAdmissibleIdeal X'.F.X J → ∀ P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X,
    supIdealNormOnMoves V N X' J P false = supIdealNormOnMoves V N X' J P true

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.ClosedBallEqOfMemOpenBall [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety (some N) → TubeCoveredByUntiltPoints V t X'.F →
  ∀ (P Q R : UntiltPoint V k K' t) (r : NNReal), r < 1 → P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X → Q ∈ untiltTube (V := V) (t := t) X'.F X'.F.X →
    R ∈ untiltTube (V := V) (t := t) X'.F X'.F.X →
    InBall (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom k K K') P Q r true →
    (InBall (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom k K K') Q R r false ↔
      InBall (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom k K K') P R r false)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves.ValuationEqOfIsTiltAt : Prop := ∀ (K' : Type u) [Field K'] [Algebra k K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O]
  [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) {m : ℕ} {t : Fin m → k}, UntiltFieldIsValued V →
  ∀ (P : UntiltPoint V k K' t) (x : K') (a b : O), IsTiltAt P x a → IsTiltAt P x b → V.v a = V.v b

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedOpenMoves
