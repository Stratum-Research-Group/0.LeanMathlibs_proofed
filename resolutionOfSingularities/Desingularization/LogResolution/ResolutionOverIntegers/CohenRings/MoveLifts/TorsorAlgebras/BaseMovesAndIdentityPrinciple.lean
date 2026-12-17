import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartTransition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionModPMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

universe u w w'

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {mt : ℕ} {t : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N : ℕ} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace k K'}
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

def BaseMovesClose {r₁ r₂ : ℕ} {R₁ R₂ : Subalgebra k K'} (D₁ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₁ R₁) (D₂ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₂ R₂) (j₁ : D₁.c.S →+* WittVector p O) (j₂ : D₂.c.S →+* WittVector p O)
    (β : Fin D₁.cB.n → O) (β' : Fin D₂.cB.n → O) (ϖ : ℝ≥0) : Prop :=
  ∀ (jb : D₁.cB.S →+* WittVector p O) (jb' : D₂.cB.S →+* WittVector p O),
    IsMoveLift Vp D₁.cB.C N (j₁.comp D₁.B.L.Φ) β jb → IsMoveLift Vp D₂.cB.C N (j₂.comp D₂.B.L.Φ) β' jb' →
    IsDistinguished Vp (jb (D₁.cB.C.definingEquation p)) → IsDistinguished Vp (jb' (D₂.cB.C.definingEquation p)) →
    ∀ (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (τb : Fin D₁.cB.n → O) (j'' : D₂.cB.S →+* WittVector p O) (τ'' : Fin D₂.cB.n → O),
    IsChartLift D₁.cB (AlgHom.id k K) Q jb τb → IsChartLift D₂.cB (AlgHom.id k K) Q j'' τ'' →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp D₂.cB.C jb' j'' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D₂.cB.C jb' j'' ≤ ϖ ^ (N + 1)
end

variable (k : Type u) [CommRing k]

def BaseMovesCloseUnique : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) {mt : ℕ}
  (t : Fin mt → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
  (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O), 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N →
  ∀ (r₁ r₂ : ℕ) (R₁ R₂ : Subalgebra k K') (D₁ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₁ R₁) (D₂ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₂ R₂)
    (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K' t) (j₁ : D₁.c.S →+* WittVector p O) (τ₁ : Fin D₁.c.n → O) (j₂ : D₂.c.S →+* WittVector p O)
    (τ₂ : Fin D₂.c.n → O) (β : Fin D₁.cB.n → O) (β' β'' : Fin D₂.cB.n → O),
    P ∈ untiltTube X'.F V → IsChartLift D₁.c (AlgHom.id k K') P j₁ τ₁ → IsChartLift D₂.c (AlgHom.id k K') P j₂ τ₂ →
    BaseMovesClose D₁ D₂ j₁ j₂ β β' (Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i)) →
    BaseMovesClose D₁ D₂ j₁ j₂ β β'' (Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i)) →
    ∀ i, β' i - β'' i ∈ Ideal.span {∏ i, τ₁ i ^ D₁.c.C.α i}

def BaseMovesCloseSymmTrans : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) {mt : ℕ}
  (t : Fin mt → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
  (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O), 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N →
  ∀ (r₁ r₂ r₃ : ℕ) (R₁ R₂ R₃ : Subalgebra k K') (D₁ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₁ R₁)
    (D₂ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₂ R₂) (D₃ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₃ R₃)
    (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K' t) (j₁ : D₁.c.S →+* WittVector p O) (τ₁ : Fin D₁.c.n → O) (j₂ : D₂.c.S →+* WittVector p O)
    (τ₂ : Fin D₂.c.n → O) (j₃ : D₃.c.S →+* WittVector p O) (τ₃ : Fin D₃.c.n → O)
    (β₁ : Fin D₁.cB.n → O) (β₂ : Fin D₂.cB.n → O) (β₃ : Fin D₃.cB.n → O),
    P ∈ untiltTube X'.F V → IsChartLift D₁.c (AlgHom.id k K') P j₁ τ₁ → IsChartLift D₂.c (AlgHom.id k K') P j₂ τ₂ →
    IsChartLift D₃.c (AlgHom.id k K') P j₃ τ₃ →
    (BaseMovesClose D₁ D₂ j₁ j₂ β₁ β₂ (Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i)) →
      BaseMovesClose D₂ D₁ j₂ j₁ β₂ β₁ (Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i))) ∧
    (BaseMovesClose D₁ D₂ j₁ j₂ β₁ β₂ (Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i)) →
      BaseMovesClose D₂ D₃ j₂ j₃ β₂ β₃ (Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i)) →
      BaseMovesClose D₁ D₃ j₁ j₃ β₁ β₃ (Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i)))

def ExistsLocalBaseTransition : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) {mt : ℕ}
  (t : Fin mt → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
  (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O), 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N →
  ∀ (r₁ r₂ : ℕ) (R₁ R₂ R : Subalgebra k K') (D₁ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₁ R₁) (D₂ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₂ R₂),
    R ∈ spec D₁.c.A → R ∈ spec D₂.c.A → (1 : K') ∉ pullback X'.F.X X'.F.π R →
    ∃ (d : D₁.c.S) (Jn : Matrix (Fin D₂.cB.n) (Fin D₁.cB.n) D₁.c.S) (m : ℕ) (w : Fin l → ℤ),
      d ∈ D₁.𝒢.𝒜 w ∧ (∃ a : D₁.c.A, Ideal.Quotient.mk _ d = reductionModPMonomial D₁.c a ∧ IsUnitIn R (a : K') ∧
        ∀ a₂ : D₂.c.A, ∃ (a₁ : D₁.c.A) (e : ℕ), (a₂ : K') * (a : K') ^ e = (a₁ : K')) ∧ (∀ i j, Jn i j ∈ D₁.𝒢.𝒜 (m • w)) ∧
      IsBaseTransitionMatrix D₁ D₂ d Jn m

def MoveLiftParamsCongrOfClose {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (nB : ℕ) (SB : Type w') [CommRing SB] : Prop :=
  MonicPolynomialsHaveRoots V → ∀ (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ) (j jb jb' : SB →+* WittVector p O) (τ β β' : Fin nB → O), 1 ≤ N →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ → IsDistinguished V (j (CB.definingEquation p)) → IsMoveLift V CB N j β jb → IsMoveLift V CB N j β' jb' →
    IsDistinguished V (jb (CB.definingEquation p)) → IsDistinguished V (jb' (CB.definingEquation p)) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB jb jb' ≤ V.v (∏ i, τ i ^ CB.α i) ^ (N + 1) →
    ∀ i, β i - β' i ∈ Ideal.span {∏ i, τ i ^ CB.α i}

def ExistsCloseLiftOfSimilarMoves : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) {mt : ℕ}
  (t : Fin mt → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
  (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O), 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) →
  ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N →
  ∀ (r₁ r₂ : ℕ) (R₁ R₂ : Subalgebra k K') (D₁ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₁ R₁) (D₂ : GradedLocalExpansionDataAt p F₀ N X' V Vp r₂ R₂)
    (P Q₁ Q₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K' t) (j₁ jQ₁ : D₁.c.S →+* WittVector p O) (τ₁ τQ₁ : Fin D₁.c.n → O)
    (j₂ jQ₂ : D₂.c.S →+* WittVector p O) (τ₂ τQ₂ : Fin D₂.c.n → O)
    (β₁ : Fin D₁.cB.n → O) (β₂ : Fin D₂.cB.n → O)
    (jb₁ : D₁.cB.S →+* WittVector p O) (jb₂ j'' : D₂.cB.S →+* WittVector p O)
    (Qb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (τb : Fin D₁.cB.n → O) (τ'' : Fin D₂.cB.n → O),
    P ∈ untiltTube X'.F V → Q₁ ∈ untiltTube X'.F V → Q₂ ∈ untiltTube X'.F V →
    IsChartLift D₁.c (AlgHom.id k K') P j₁ τ₁ → IsChartLift D₂.c (AlgHom.id k K') P j₂ τ₂ →
    IsChartLift D₁.c (AlgHom.id k K') Q₁ jQ₁ τQ₁ → IsChartLift D₂.c (AlgHom.id k K') Q₂ jQ₂ τQ₂ →
    IsMoveLift Vp D₁.cB.C N (j₁.comp D₁.B.L.Φ) β₁ jb₁ → IsMoveLift Vp D₂.cB.C N (j₂.comp D₂.B.L.Φ) β₂ jb₂ →
    IsDistinguished Vp (jb₁ (D₁.cB.C.definingEquation p)) → IsDistinguished Vp (jb₂ (D₂.cB.C.definingEquation p)) →
    IsSimilar Vp D₁.cB.C N jb₁ (jQ₁.comp D₁.B.L.Φ) (fun a => j₁ (D₁.B.v a)) (fun a => jQ₁ (D₁.B.v a))
      (Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i)) →
    IsSimilar Vp D₂.cB.C N jb₂ (jQ₂.comp D₂.B.L.Φ) (fun a => j₂ (D₂.B.v a)) (fun a => jQ₂ (D₂.B.v a))
      (Vp.v (∏ i, τ₂ i ^ D₂.c.C.α i)) →
    IsChartLift D₁.cB (AlgHom.id k K) Qb jb₁ τb → IsChartLift D₂.cB (AlgHom.id k K) Qb j'' τ'' →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp D₂.cB.C jb₂ j'' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D₂.cB.C jb₂ j'' ≤ Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i) ^ (N + 1) →
    ∃ (j' : D₁.c.S →+* WittVector p O) (τ' : Fin D₁.c.n → O), IsChartLift D₁.c (AlgHom.id k K') Q₂ j' τ' ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp D₁.c.C jQ₁ j' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D₁.c.C jQ₁ j' ≤ Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i)

def IsDVRLike {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    {C : Type w} [CommRing C] (φ : C →+* O) (f : C) (M : ℕ) : Prop :=
  ∀ c : C, V.v (φ c) = 1 ∨ V.v (φ c) ^ M ≤ V.v (φ f)

def IdentityPrincipleOnDVRLikePoints {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (κ : Type u) [Field κ] [CharP κ p] : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ → ∀ (C : Type w) [CommRing C] [IsDomain C] [Algebra κ C] [Algebra.EssFiniteType κ C]
    {ι : Type} [Fintype ι] (x : ι → C) (α : ι → ℕ), (∀ i, Prime (x i) ∨ IsUnit (x i)) → (∏ i, x i ^ α i) ≠ 0 →
    ∀ c : C, (∀ φ : C →+* O, φ (∏ i, x i ^ α i) ≠ 0 → V.v (φ (∏ i, x i ^ α i)) < 1 →
      IsDVRLike V φ (∏ i, x i ^ α i) (∑ i, α i) → φ c ∈ Ideal.span {φ (∏ i, x i ^ α i)}) →
    c ∈ Ideal.span {∏ i, x i ^ α i}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
