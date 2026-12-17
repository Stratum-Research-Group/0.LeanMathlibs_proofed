import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable (k : Type u) [CommRing k]

def ExistsChartLiftOfUntiltPoint [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K]
  [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ)
  [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
  (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t), (∀ R ∈ F₀.X, IsStrictNormalCrossingsPrincipal F₀.π R) →
  ∀ (P : UntiltPoint V k K' t) (w : LocalSeminorm k K), w.R = comapBase P.R → (∀ f : K, w.v f = P.seminorm (algebraMap K K' f)) →
    w ∈ F₀.tube F₀.X → idealNorm F₀.X F₀.π w < 1 →
    ∃ (c : ZariskiChart p F₀.π F₀.X) (j : c.S →+* WittVector p O) (τ : Fin c.n → O),
      IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ

def MonomialNormConstOnOpenBall : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O]
  [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (mt : ℕ) (t : Fin mt → k), UntiltFieldIsValued V →
  ∀ (π : IdealSheaf k K) (U : PointSpace k K) (c : ZariskiChart p π U) (P Q : UntiltPoint V k K' t) (j j' : c.S →+* WittVector p O)
    (τ τ' : Fin c.n → O), IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ →
    IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j' → (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1 →
    Q.seminorm (algebraMap K K' ((∏ i, c.xA i ^ c.C.α i : c.A) : K)) =
      P.seminorm (algebraMap K K' ((∏ i, c.xA i ^ c.C.α i : c.A) : K))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity
