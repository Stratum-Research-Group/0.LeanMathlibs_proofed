import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedLocalExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionModPMonomial
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

section
variable (p : ℕ) [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]

noncomputable def homogeneousSubgroup {j : ℕ} {W : Type} [AddCommGroup W] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S)
    (wS : (Fin j → ℤ) →+ W) (wL : Fin n ⊕ Fin r' → W) (w : W) : AddSubgroup (TorsorCoordRing p C r') :=
  AddSubgroup.closure {x | ∃ (l : Fin j → ℤ) (s : S) (ap am : Fin n ⊕ Fin r' → ℕ), s ∈ 𝒜 l ∧ (∀ i ∉ C.xs, am (Sum.inl i) = 0) ∧
    wS l + ∑ v, ((ap v : ℤ) - (am v : ℤ)) • wL v = w ∧
    x * ∏ v, (algebraMap _ (TorsorCoordRing p C r') (MvPolynomial.X v : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) ^ am v =
      ofChartRing (p := p) (r' := r') C s *
        ∏ v, (algebraMap _ (TorsorCoordRing p C r') (MvPolynomial.X v : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) ^ ap v}

def IsHomogeneousExpansion {j nB : ℕ} {W : Type} [AddCommGroup W] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S)
    (wS : (Fin j → ℤ) →+ W) (wL : Fin n ⊕ Fin r' → W) (τL : LocalTranslation p C r' nB) : Prop :=
  (∀ d, τL.h.coeff d ∈ homogeneousSubgroup p C r' 𝒜 wS wL 0) ∧
  ∀ w, ∀ x ∈ homogeneousSubgroup p C r' 𝒜 wS wL w, ∃ (m : ℕ) (P : MvPolynomial (Fin nB) (TorsorCoordRing p C r')),
    (∀ d, P.coeff d ∈ homogeneousSubgroup p C r' 𝒜 wS wL w) ∧ τL.tau x * algebraMap _ _ τL.h ^ m = algebraMap _ _ P

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable (p : ℕ) [Fact p.Prime] {mt : ℕ} {t : Fin mt → k}

def DenominatorHasWeightZero {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace k K'} {R : Subalgebra k K'}
    (D : NaturalChartAtPoint p F₀ N X' V R) : Prop :=
  ∀ d, ∃ s ∈ D.𝒢.𝒜 0, D.G.h₀.coeff d = Ideal.Quotient.mk _ s

def NaturalChartsCoverBoundaryWithWeightZero (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') : Prop :=
  ∀ R ∈ V, (1 : K') ∉ pullback X'.F.X X'.F.π R → ∃ D : NaturalChartAtPoint p F₀ N X' V R, IsMonomialBaseLift D.B ∧
    (∀ i ∈ D.c.C.xs, ((D.c.xA i : D.c.A) : K') ∈ nonUnitsIn R) ∧ DenominatorHasWeightZero p D

end

variable (k : Type u) [CommRing k]

def ExpansionIsHomogeneousOfPosLevel : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) {mt : ℕ}
  (t : Fin mt → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (r' : ℕ)
  (R : Subalgebra k K') (D : GradedLocalExpansionDataAt p F₀ N X' V Vp r' R), ExistsWittBase p red t → 1 ≤ N → DenominatorHasWeightZero p D.toNaturalChartAtPoint →
  ∀ (W : Type) [AddCommGroup W] (wS : (Fin l → ℤ) →+ W) (wL : Fin D.c.n ⊕ Fin r' → W),
    IsHomogeneousExpansion p D.c.C r' D.𝒢.𝒜 wS wL D.τL

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
