import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

variable (k : Type u) [CommRing k]

def OpenMovePreservesMonomialsOnBlowupOverBase [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u)
  [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (W U : PointSpace k K') (m : IdealSheaf k K'), X'.F.IsBlowupModel W → IsOpenSubspace U W → X'.F.G.IsCoveredByHomogeneousCharts U →
    IsEquivariant V t N? X' U → IsCoherentIdeal U m → X'.F.G.IsHomogeneousIdeal U m →
    (∀ R ∈ U, IsMonomialIdealAt (pullback X'.F.X X'.F.π) m R) →
  ∀ (P Q : UntiltPoint V k K' t) (R' : Subalgebra k K'), IsMove N? X' P Q true → R' ∈ normalizedBlowup U m → IsCenter P R' →
    HasSameGeometricCenter P Q R' ∧ ∀ g ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R', Q.seminorm g = P.seminorm g

def NearOnChartOfNearAtCenter : Prop := ∀ {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] (p : ℕ) [Fact p.Prime]
  (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) {mt : ℕ} {t : Fin mt → k},
  MonicPolynomialsHaveRoots V → UntiltFieldIsValued V → ∀ (π : IdealSheaf k K') (U : PointSpace k K') (c : ZariskiChart p π U) (R : Subalgebra k K'), R ∈ spec c.A →
  ∀ (P Q : UntiltPoint V k K' t) (j j' : c.S →+* WittVector p O) (τ τ' : Fin c.n → O),
    IsChartLift c (AlgHom.id k K') P j τ → IsChartLift c (AlgHom.id k K') Q j' τ' → IsCenter P R → IsCenter Q R →
    NearAt π R P Q → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j'

def OpenMoveNearAtCenterOfSameGeometricCenter [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u)
  [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), IsBase F₀.toEquivariantBoundaryVariety N? →
  ∀ (J : IdealSheaf k K') (U : PointSpace k K'), X'.F.IsAdmissibleIdeal X'.F.X J → IsOpenSubspace U (normalizedBlowup X'.F.X J) →
    ∀ (P Q : UntiltPoint V k K' t) (R : Subalgebra k K'), P ∈ untiltTube (V := V) (t := t) X'.F U → R ∈ U → IsCenter P R →
    IsMove N? X' P Q true → HasSameGeometricCenter P Q R → NearAt (pullback X'.F.X X'.F.π) R P Q

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
