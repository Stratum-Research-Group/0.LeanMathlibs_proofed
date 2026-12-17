import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedLocalExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionModPMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {mt : ℕ} {t : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N : ℕ} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace k K'}
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

noncomputable def localEquationOfLabel {r' : ℕ} {R : Subalgebra k K'} (D : GradedLocalExpansionDataAt p F₀ N X' V Vp r' R) {r : ℕ}
    (lab : {i // i ∈ D.c.C.xs} ⊕ Fin r' ≃ Fin r) (kk : Fin r) : K' :=
  match lab.symm kk with
  | Sum.inl i => ((D.c.xA i.1 : D.c.A) : K')
  | Sum.inr _ => 1

noncomputable def torsorCoordOfLabel {r' : ℕ} {R : Subalgebra k K'} (D : GradedLocalExpansionDataAt p F₀ N X' V Vp r' R) {r : ℕ}
    (lab : {i // i ∈ D.c.C.xs} ⊕ Fin r' ≃ Fin r) (kk : Fin r) : TorsorCoordRing p D.c.C r' :=
  match lab.symm kk with
  | Sum.inl i => torsorCoord (p := p) (r' := r') D.c.C i.1
  | Sum.inr e => algebraMap _ _ (MvPolynomial.X (Sum.inr e) : MvPolynomial (Fin D.c.n ⊕ Fin r') (QuotientPMonomial p D.c.C))

noncomputable def torsorVarOfLabel {r' : ℕ} {R : Subalgebra k K'} (D : GradedLocalExpansionDataAt p F₀ N X' V Vp r' R) {r : ℕ}
    (lab : {i // i ∈ D.c.C.xs} ⊕ Fin r' ≃ Fin r) (kk : Fin r) : TorsorCoordRing p D.c.C r' :=
  match lab.symm kk with
  | Sum.inl i => algebraMap _ _ (MvPolynomial.X (Sum.inl i.1) : MvPolynomial (Fin D.c.n ⊕ Fin r') (QuotientPMonomial p D.c.C))
  | Sum.inr e => algebraMap _ _ (MvPolynomial.X (Sum.inr e) : MvPolynomial (Fin D.c.n ⊕ Fin r') (QuotientPMonomial p D.c.C))

set_option maxHeartbeats 1600000 in
structure ChartTransition {r₁ r₂ r : ℕ} {R₁ R₂ : Subalgebra k K'} (D₁ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₁ R₁)
    (D₂ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₂ R₂) (lab₁ : {i // i ∈ D₁.c.C.xs} ⊕ Fin r₁ ≃ Fin r)
    (lab₂ : {i // i ∈ D₂.c.C.xs} ⊕ Fin r₂ ≃ Fin r) (R : Subalgebra k K') where
  dS : D₁.c.S
  hom : ∃ w, dS ∈ D₁.𝒢.𝒜 w
  dA : D₁.c.A
  hd : Ideal.Quotient.mk _ dS = reductionModPMonomial D₁.c dA
  unit : IsUnitIn R (dA : K')
  cov : ∀ a₂ : D₂.c.A, ∃ (a₁ : D₁.c.A) (m : ℕ), (a₂ : K') * (dA : K') ^ m = (a₁ : K')
  ovl : TorsorCoordRing p D₂.c.C r₂ →+* Localization.Away (ofChartRing (p := p) (r' := r₁) D₁.c.C dS)
  hS : ∀ (s₂ : D₂.c.S) (s₁ : D₁.c.S) (m : ℕ) (a₂ : D₂.c.A) (a₁ : D₁.c.A), Ideal.Quotient.mk _ s₂ = reductionModPMonomial D₂.c a₂ →
    Ideal.Quotient.mk _ s₁ = reductionModPMonomial D₁.c a₁ → (a₂ : K') * (dA : K') ^ m = (a₁ : K') →
    ovl (ofChartRing (p := p) (r' := r₂) D₂.c.C s₂) * algebraMap _ _ (ofChartRing (p := p) (r' := r₁) D₁.c.C dS) ^ m =
      algebraMap _ _ (ofChartRing (p := p) (r' := r₁) D₁.c.C s₁)
  hX : ∀ kk, ovl (torsorCoordOfLabel D₂ lab₂ kk) = algebraMap _ _ (torsorCoordOfLabel D₁ lab₁ kk)
  hL : ∀ kk (s₁ : D₁.c.S) (m : ℕ) (a₁ : D₁.c.A), Ideal.Quotient.mk _ s₁ = reductionModPMonomial D₁.c a₁ →
    (a₁ : K') = (dA : K') ^ m * (localEquationOfLabel D₁ lab₁ kk / localEquationOfLabel D₂ lab₂ kk) →
    ovl (torsorVarOfLabel D₂ lab₂ kk) * algebraMap _ _ (ofChartRing (p := p) (r' := r₁) D₁.c.C dS) ^ m =
      algebraMap _ _ (torsorVarOfLabel D₁ lab₁ kk * ofChartRing (p := p) (r' := r₁) D₁.c.C s₁)
  hU : ∀ i ∉ D₂.c.C.xs,
    ovl (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin D₂.c.n ⊕ Fin r₂) (QuotientPMonomial p D₂.c.C))) = 0

def IsBaseTransitionMatrix {r₁ r₂ : ℕ} {R₁ R₂ : Subalgebra k K'} (D₁ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₁ R₁) (D₂ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₂ R₂) (dS : D₁.c.S) (Jn : Matrix (Fin D₂.cB.n) (Fin D₁.cB.n) D₁.c.S) (m : ℕ) : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K' t) (j₁ : D₁.c.S →+* WittVector p O) (τ₁ : Fin D₁.c.n → O)
    (j₂ : D₂.c.S →+* WittVector p O) (τ₂ : Fin D₂.c.n → O),
    IsChartLift D₁.c (AlgHom.id k K') P j₁ τ₁ → IsChartLift D₂.c (AlgHom.id k K') P j₂ τ₂ → IsUnit (j₁ dS) →
    ∀ (β : Fin D₁.cB.n → O) (β' : Fin D₂.cB.n → O),
    (∀ i, WittVector.constantCoeff (j₁ dS) ^ m * β' i -
        ∑ j, WittVector.constantCoeff (j₁ (Jn i j)) * β j ∈ Ideal.span {∏ i, τ₁ i ^ D₁.c.C.α i}) →
    ∀ (jb : D₁.cB.S →+* WittVector p O) (jb' : D₂.cB.S →+* WittVector p O),
    IsMoveLift Vp D₁.cB.C N (j₁.comp D₁.B.L.Φ) β jb → IsMoveLift Vp D₂.cB.C N (j₂.comp D₂.B.L.Φ) β' jb' →
    IsDistinguished Vp (jb (D₁.cB.C.definingEquation p)) → IsDistinguished Vp (jb' (D₂.cB.C.definingEquation p)) →
    ∀ (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (τb : Fin D₁.cB.n → O) (j'' : D₂.cB.S →+* WittVector p O) (τ'' : Fin D₂.cB.n → O),
    IsChartLift D₁.cB (AlgHom.id k K) Q jb τb → IsChartLift D₂.cB (AlgHom.id k K) Q j'' τ'' →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp D₂.cB.C jb' j'' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D₂.cB.C jb' j'' ≤ Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i) ^ (N + 1)
end

variable (k : Type u) [CommRing k]

def IsBaseTransitionMatrixOne : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Algebra K K']
  [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) {mt : ℕ}
  (t : Fin mt → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N →
  ∀ (r₁ : ℕ) (R₁ : Subalgebra k K') (D₁ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₁ R₁),
    IsBaseTransitionMatrix D₁ D₁ 1 (1 : Matrix (Fin D₁.cB.n) (Fin D₁.cB.n) D₁.c.S) 0

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
