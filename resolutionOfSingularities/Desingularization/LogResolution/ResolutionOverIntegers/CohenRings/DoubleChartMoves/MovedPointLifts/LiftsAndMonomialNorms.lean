import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalExpansionAlongBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedLocalExpansionData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity NNReal

universe u

variable (k : Type u) [CommRing k]

def ExistsUntiltPointOfLift [IsLocalRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] (O : Type u)
  [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ)
  (e m : ℕ) (s : Fin e → k) (t : Fin m → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ →
  ∀ (π : IdealSheaf k K) (U : PointSpace k K) (c : ZariskiChart p π U), (∀ R ∈ spec c.A, ∀ i, algebraMap k K (t i) ∈ π R) →
  ∀ (j : c.S →+* WittVector p O) (τ : Fin c.n → O),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C j τ → IsDistinguished Vp (j (c.C.definingEquation p)) → ∃ Q : UntiltPoint Vp k K t, IsChartLift c (AlgHom.id k K) Q j τ

def ExistsRestrictionPreservingLifts : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (p : ℕ) [Fact p.Prime]
  (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → k)
  (ι : K →ₐ[k] K') (P : UntiltPoint Vp k K' t), ∃ PB : UntiltPoint Vp k K t,
  ∀ (π : IdealSheaf k K) (U : PointSpace k K) (c : ZariskiChart p π U) (j : c.S →+* WittVector p O) (τ : Fin c.n → O),
    IsChartLift c ι P j τ → IsChartLift c (AlgHom.id k K) PB j τ

def LiftsOfSamePointNear : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (p : ℕ) [Fact p.Prime]
  (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → k),
  MonicPolynomialsHaveRoots Vp → ∀ (π : IdealSheaf k K) (U : PointSpace k K) (c : ZariskiChart p π U) (ι : K →ₐ[k] K') (Q : UntiltPoint Vp k K' t)
    (j j' : c.S →+* WittVector p O) (τ τ' : Fin c.n → O),
    IsChartLift c ι Q j τ → IsChartLift c ι Q j' τ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c.C j j' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' = 0

def MoveLiftIsLiftWithinDist : Prop := ∀ {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (nB : ℕ) (SB : Type u) [CommRing SB], MonicPolynomialsHaveRoots V →
  ∀ (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ) (j jb : SB →+* WittVector p O) (τ β : Fin nB → O), 1 ≤ N →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMoveLift V CB N j β jb → IsDistinguished V (jb (CB.definingEquation p)) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB jb τ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB j jb ≤ V.v (∏ i, τ i ^ CB.α i) ^ N

def LiftMonomialNormEqIdealNorm [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
  [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k),
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
  (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O), 1 ≤ N → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → MonicPolynomialsHaveRoots Vp →
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.StandingHypotheses p F₀ X' V Vp N →
  ∀ (c : ZariskiChart p (pullback X'.F.X X'.F.π) V) (P : UntiltPoint Vp k K' t) (j : c.S →+* WittVector p O) (τ : Fin c.n → O),
    P ∈ untiltTube X'.F V → IsChartLift c (AlgHom.id k K') P j τ →
    (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) = untiltIdealNorm V (pullback X'.F.X X'.F.π) P

def GradedDataBaseLiftIsLift : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] {mt : ℕ} (t : Fin mt → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ)
  {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O), MonicPolynomialsHaveRoots Vp →
  ∀ (r' : ℕ) (R : Subalgebra k K') (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLocalExpansionDataAt p F₀ N X' V Vp r' R) (P : UntiltPoint Vp k K' t)
    (j : D.c.S →+* WittVector p O) (τ : Fin D.c.n → O), IsChartLift D.c (AlgHom.id k K') P j τ →
    ∃ τB : Fin D.cB.n → O, IsChartLift D.cB (IsScalarTower.toAlgHom k K K') P (j.comp D.B.L.Φ) τB ∧
      Vp.v (∏ i, τB i ^ D.cB.C.α i) = Vp.v (∏ i, τ i ^ D.c.C.α i) ∧ IsDistinguished Vp (j (D.B.L.Φ (D.cB.C.definingEquation p)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
