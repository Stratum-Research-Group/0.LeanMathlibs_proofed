import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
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
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltPointLiesOver (P'' : UntiltPoint V k K'' t) (P : UntiltPoint V k K' t) : Prop :=
  comapBase (K := K') P''.R = P.R ∧ ∀ (f : K') (h : f ∈ P.R) (h'' : algebraMap K' K'' f ∈ P''.R) (a : WittVector p O),
    untiltFieldNorm V P''.ξ (P''.η ⟨_, h''⟩ - algebraMap (UntiltRing V P''.ξ) (UntiltField V P''.ξ) (Ideal.Quotient.mk _ a)) =
    untiltFieldNorm V P.ξ (P.η ⟨f, h⟩ - algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ a))
end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BoundaryIdealGeneratedByBase [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K''),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp →
  ∀ R ∈ normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r),
    pullback X''.F.X X''.F.π R ⊆ spanIn R (algebraMap K' K'' '' pullback X'.F.X X'.F.π (comapBase (K := K') R))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ExistsLiftOfOpenMoveOfCube [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K'') (c₀ : ℕ),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp → 0 < c₀ → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame X'.F c₀ T X''.F →
  ∀ P ∈ untiltTube (V := V) (t := t) X'.F (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r))), ∀ Q, IsMove (some N) X' P Q true →
    ∃ (P'' Q'' : UntiltPoint V k K'' t) (vb : O), UntiltPointLiesOver P'' P ∧ UntiltPointLiesOver Q'' Q ∧
      P'' ∈ untiltTube X''.F (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)) ∧ Q'' ∈ untiltTube X''.F X''.F.X ∧
      IsTiltAt P'' T vb ∧ IsTiltAt Q'' T vb ∧ untiltIdealNorm X''.F.X X''.F.π P'' = untiltIdealNorm X'.F.X X'.F.π P

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantTorusQuotientOfCube [IsLocalRing k] : Prop := ∀ (K K' K'' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
  (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k)
  (F₀ : EquivariantBoundaryVariety k K 0) (N l : ℕ) (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'')
  (Nn Dd : IdealSheaf k K') (r : ℕ) (T : K'') (Wp Vp : PointSpace k K'') (c₀ : ℕ),
  TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp → 0 < c₀ → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame X'.F c₀ T X''.F →
  IsEquivariant V t (some N) X'' (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)) →
    (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)), IsLogRegular (pullback X'.F.X X'.F.π) R) →
    IsEquivariant V t (some N) X' (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K') (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
