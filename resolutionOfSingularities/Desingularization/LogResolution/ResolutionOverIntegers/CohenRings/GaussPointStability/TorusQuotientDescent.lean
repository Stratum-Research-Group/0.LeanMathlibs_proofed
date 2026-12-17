import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusDescentHypotheses [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] (red : k →+* κ) {e mt : ℕ} (s : Fin e → k) (t : Fin mt → k)
    (φ : k →+* k) (V : PerfectCompleteValuation p O) (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K')
    (X'' : FrameOverBase F₀ (l + 1) K'') (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K'') : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ ∧ MonicPolynomialsHaveRoots V ∧ UntiltFieldIsValued V ∧
  (F₀.p = p ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F₀ t) ∧ IsBase F₀ (some N) ∧ TubeCoveredByUntiltPoints V t X'.F ∧ TubeCoveredByUntiltPoints V t X''.F ∧ 0 < r ∧
  X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T ∧
  X'.F.IsAdmissibleIdeal X'.F.X Nn ∧ X'.F.IsAdmissibleIdeal X'.F.X Dd ∧
  X''.F.IsBlowupModel Wp ∧ IsOpenSubspace Vp Wp ∧ Vp.Nonempty ∧ X''.F.G.IsCoveredByHomogeneousCharts Vp ∧
  (∀ R ∈ Vp, ∃ m₁ m₂ : K', pullToExtension X'.F.X Nn R = spanIn R {algebraMap K' K'' m₁} ∧
    pullToExtension X'.F.X Dd R = spanIn R {algebraMap K' K'' m₂} ∧ IsUnitIn R (algebraMap K' K'' (m₂ / m₁) * T ^ r)) ∧
  (∀ R ∈ Vp, IsStrictNormalCrossingsPrincipal (pullback X''.F.X X''.F.π) R) ∧ IsEquivariant V t (some N) X'' Vp
end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductIsCoherent [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K''),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp →
  IsCoherentIdeal Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductIsHomogeneous [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K''),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp →
  X''.F.G.IsHomogeneousIdeal Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductIsCosupported [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K''),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp →
  IsCosupportedIn Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) (pullback X''.F.X X''.F.π)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealNormConstOnOpenMoves [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K''),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ →
  ∀ lw : ℕ, lw < r → ∀ P ∈ untiltTube (V := V) (t := t) X''.F Vp, ∀ Q, IsMove (some N) X'' P Q true →
    untiltIdealNorm Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal X''.F.G lw) Q = untiltIdealNorm Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal X''.F.G lw) P

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealProductNormConstOfFactors [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K''),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp →
  ∀ P ∈ untiltTube (V := V) (t := t) X''.F Vp, ∀ Q, IsMove (some N) X'' P Q true →
    (∀ lw : ℕ, lw < r → untiltIdealNorm Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal X''.F.G lw) Q = untiltIdealNorm Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal X''.F.G lw) P) →
    untiltIdealNorm Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) Q = untiltIdealNorm Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) P

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupOfWeightIdealProductIsCovered [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K''),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp →
  IsOpenSubspace (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)) (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)) ∧ (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)).Nonempty ∧
    X''.F.G.IsCoveredByHomogeneousCharts (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupIsLogRegularPrincipal [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K''),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp →
  ∀ R ∈ normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r), IsLogRegularPrincipal (pullback X''.F.X X''.F.π) R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusQuotientIsLogRegularPrincipal [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K''),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp →
  ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)), IsLogRegularPrincipal (pullback X'.F.X X'.F.π) R

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
