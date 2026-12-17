import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TeichmullerSpanConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.BaseMovesAndIdentityPrinciple
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.TorusVarietyWithBoundary
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsCommonCenterOfChartLifts : Prop := ∀ (k K K' : Type u) [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {mt : ℕ} (t : Fin mt → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
  (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (Vp : PerfectCompleteValuation p O), 1 ≤ N → F₀.p = p →
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N →
  ∀ (c₁ c₂ : ZariskiChart p (pullback X'.F.X X'.F.π) V) (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K' t) (j₁ : c₁.S →+* WittVector p O)
    (τ₁ : Fin c₁.n → O) (j₂ : c₂.S →+* WittVector p O) (τ₂ : Fin c₂.n → O), Q ∈ untiltTube X'.F V →
    IsChartLift c₁ (AlgHom.id k K') Q j₁ τ₁ → IsChartLift c₂ (AlgHom.id k K') Q j₂ τ₂ →
    ∃ Rz : Subalgebra k K', Rz ∈ spec c₁.A ∧ Rz ∈ spec c₂.A ∧ (∀ x ∈ Rz, x ∈ Q.R ∧ Q.seminorm x ≤ 1) ∧
      (∀ x ∈ Rz, ∃ a d : c₁.A, Q.seminorm (d : K') = 1 ∧ x * (d : K') = (a : K')) ∧
      (∀ x ∈ Rz, ∃ a d : c₂.A, Q.seminorm (d : K') = 1 ∧ x * (d : K') = (a : K'))

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {KY : Type u} [Field KY] [Algebra kb KY]
  (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY)

def ExistsMovedLiftAt : Prop :=
  ∀ a (φ : G.A a →+* O), φ (G.πA a) ≠ 0 → Vp.v (φ (G.πA a)) < 1 →
    ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j : (G.L a).tauData.c.S →+* WittVector p O) (τ : Fin (G.L a).tauData.c.n → O),
    P ∈ untiltTube X'.F V →
    IsChartLift (G.L a).tauData.c (AlgHom.id Λ KV) P j τ → Vp.v (φ (G.πA a)) = Vp.v (∏ c, τ c ^ (G.L a).tauData.c.C.α c) →
    (G.L a).IsReductionOf (G.πA a) (G.XA a) (G.sE a) φ j →
    ∃ (jb : (G.L a).tauData.cB.S →+* WittVector p O) (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (jQ : (G.L a).tauData.c.S →+* WittVector p O)
      (τQ : Fin (G.L a).tauData.c.n → O),
      IsMoveLift Vp (G.L a).tauData.cB.C N (j.comp (G.L a).tauData.B.L.Φ) (fun c => φ (G.bY a c)) jb ∧
      IsDistinguished Vp (jb ((G.L a).tauData.cB.C.definingEquation p)) ∧ Q ∈ untiltTube X'.F V ∧ IsChartLift (G.L a).tauData.c (AlgHom.id Λ KV) Q jQ τQ ∧
      IsSimilar Vp (G.L a).tauData.cB.C N jb (jQ.comp (G.L a).tauData.B.L.Φ) (fun v => j ((G.L a).tauData.B.v v))
        (fun v => jQ ((G.L a).tauData.B.v v)) (Vp.v (∏ c, τ c ^ (G.L a).tauData.c.C.α c)) ∧
      (G.L a).IsReductionOf (G.πA a) (G.XA a) (G.tE a) φ jQ ∧
      Vp.v (∏ c, τQ c ^ (G.L a).tauData.c.C.α c) = Vp.v (φ (G.πA a))

def ExistsCommonTubePointAt : Prop :=
  ∀ i i' (R : Subalgebra kb KY) (hi : G.A i ≤ R) (hi' : G.A i' ≤ R), R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i) →
    R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i') → ∀ φ : R →+* O, φ ⟨G.πA i, hi (G.πA i).2⟩ ≠ 0 →
    Vp.v (φ ⟨G.πA i, hi (G.πA i).2⟩) < 1 →
    ∃ (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (jQ : (G.L i).tauData.c.S →+* WittVector p O) (τQ : Fin (G.L i).tauData.c.n → O)
      (j₁ : (G.L i).tauData.c.S →+* WittVector p O) (τ₁ : Fin (G.L i).tauData.c.n → O)
      (j₂ : (G.L i').tauData.c.S →+* WittVector p O) (τ₂ : Fin (G.L i').tauData.c.n → O),
      Q ∈ untiltTube X'.F V ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp (G.L i).tauData.c.C jQ τQ ∧
      (G.L i).IsReductionOf (G.πA i) (G.XA i) (G.tE i) (φ.comp (Subalgebra.inclusion hi).toRingHom) jQ ∧
      Vp.v (∏ c, τQ c ^ (G.L i).tauData.c.C.α c) = Vp.v (φ ⟨G.πA i, hi (G.πA i).2⟩) ∧
      IsChartLift (G.L i).tauData.c (AlgHom.id Λ KV) Q j₁ τ₁ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp (G.L i).tauData.c.C jQ j₁ ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp (G.L i).tauData.c.C jQ j₁ ≤ Vp.v (φ ⟨G.πA i, hi (G.πA i).2⟩) ∧
      Vp.v (∏ c, τ₁ c ^ (G.L i).tauData.c.C.α c) = Vp.v (φ ⟨G.πA i, hi (G.πA i).2⟩) ∧
      IsChartLift (G.L i').tauData.c (AlgHom.id Λ KV) Q j₂ τ₂ ∧
      (G.L i').IsReductionOf (G.πA i') (G.XA i') (G.tE i') (φ.comp (Subalgebra.inclusion hi').toRingHom) j₂ ∧
      Vp.v (∏ c, τ₂ c ^ (G.L i').tauData.c.C.α c) = Vp.v (φ ⟨G.πA i, hi (G.πA i).2⟩)

structure CommonPointData (i i' : Fin G.m) where
  R : Subalgebra kb KY
  hi : G.A i ≤ R
  hi' : G.A i' ≤ R
  sp : R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i)
  sp' : R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i')
  u : (G.L i).CoordAlgebra →+* R ⧸ Ideal.span {(⟨G.πA i, hi (G.πA i).2⟩ : R)}
  u' : (G.L i').CoordAlgebra →+* R ⧸ Ideal.span {(⟨G.πA i, hi (G.πA i).2⟩ : R)}
  hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hi (G.πA i) (G.tE i) _ u
  hu' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hi' (G.πA i') (G.tE i') _ u'

def ChartElementsCongrModUniformizerAt : Prop := (ExistsCommonTubePointAt G) → ∀ i i' (D : CommonPointData G i i'), ∀ φ : D.R →+* O,
  φ ⟨G.πA i, D.hi (G.πA i).2⟩ ≠ 0 → Vp.v (φ ⟨G.πA i, D.hi (G.πA i).2⟩) < 1 →
  ∀ (s₁ d₁ : (G.L i).doubleChart.zc.A) (s₂ d₂ : (G.L i').doubleChart.zc.A),
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc s₁ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i').doubleChart.zc d₂ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i').doubleChart.zc s₂ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc d₁ →
  ∀ c : D.R, Ideal.Quotient.mk _ c =
      D.u (ofChartAlgebra p (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.numUnmatched s₁) *
        D.u' (ofChartAlgebra p (G.L i').doubleChart.zc (G.L i').doubleChart.P.J (G.L i').doubleChart.P.numUnmatched d₂) -
      D.u' (ofChartAlgebra p (G.L i').doubleChart.zc (G.L i').doubleChart.P.J (G.L i').doubleChart.P.numUnmatched s₂) *
        D.u (ofChartAlgebra p (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.numUnmatched d₁) →
    φ c ∈ Ideal.span {φ ⟨G.πA i, D.hi (G.πA i).2⟩}

def ComponentEquationsCongrModUniformizerAt : Prop := (ExistsCommonTubePointAt G) → ∀ i i' (D : CommonPointData G i i'), ∀ φ : D.R →+* O,
  φ ⟨G.πA i, D.hi (G.πA i).2⟩ ≠ 0 → Vp.v (φ ⟨G.πA i, D.hi (G.πA i).2⟩) < 1 →
  ∀ k (s₁ d₁ : (G.L i).doubleChart.zc.A), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc s₁ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation (G.L i').doubleChart.zc (G.L i').doubleChart.P.J (G.L i').doubleChart.P.componentLabel k =
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.componentLabel k * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc d₁ →
  ∀ c : D.R, Ideal.Quotient.mk _ c =
      D.u' (torsorVar p (G.L i').doubleChart.zc.C (G.L i').doubleChart.P.J (G.L i').doubleChart.P.numUnmatched ((G.L i').doubleChart.P.componentLabel k)) *
        D.u (ofChartAlgebra p (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.numUnmatched d₁) -
      D.u (torsorVar p (G.L i).doubleChart.zc.C (G.L i).doubleChart.P.J (G.L i).doubleChart.P.numUnmatched ((G.L i).doubleChart.P.componentLabel k)) *
        D.u (ofChartAlgebra p (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.numUnmatched s₁) →
    φ c ∈ Ideal.span {φ ⟨G.πA i, D.hi (G.πA i).2⟩}

def ComponentEquationsDifferByUnitAt : Prop :=
  ∀ i i' (Rz : Subalgebra Λ KV), Rz ∈ spec (G.L i).tauData.c.A → Rz ∈ spec (G.L i').tauData.c.A →
    (1 : KV) ∉ pullback X'.F.X X'.F.π Rz → ∀ k, ∃ s₁ d₁ : (G.L i).doubleChart.zc.A, IsUnitIn Rz (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc d₁) ∧
      IsUnitIn Rz (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc s₁) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc s₁ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation (G.L i').doubleChart.zc (G.L i').doubleChart.P.J (G.L i').doubleChart.P.componentLabel k =
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.componentLabel k * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc d₁

def ExistsUnitTransitionsAt : Prop := (ExistsCommonTubePointAt G) → (ComponentEquationsDifferByUnitAt G) → ∀ i i' (D : CommonPointData G i i'),
  ¬ IsUnit (⟨G.πA i, D.hi (G.πA i).2⟩ : D.R) →
  (∀ s₂ : (G.L i').doubleChart.zc.A, ∃ s₁ d₁ : (G.L i).doubleChart.zc.A,
    IsUnit (D.u (ofChartAlgebra p (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.numUnmatched d₁)) ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i').doubleChart.zc s₂ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc d₁ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc s₁) ∧
  (∀ s₁ : (G.L i).doubleChart.zc.A, ∃ s₂ d₂ : (G.L i').doubleChart.zc.A,
    IsUnit (D.u' (ofChartAlgebra p (G.L i').doubleChart.zc (G.L i').doubleChart.P.J (G.L i').doubleChart.P.numUnmatched d₂)) ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc s₁ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i').doubleChart.zc d₂ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i').doubleChart.zc s₂) ∧
  (∀ k, ∃ s₁ d₁ : (G.L i).doubleChart.zc.A, IsUnit (D.u (ofChartAlgebra p (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.numUnmatched d₁)) ∧
    IsUnit (D.u (ofChartAlgebra p (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.numUnmatched s₁)) ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc s₁ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation (G.L i').doubleChart.zc (G.L i').doubleChart.P.J (G.L i').doubleChart.P.componentLabel k =
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.componentLabel k * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc d₁) ∧
  (∃ s₁ d₁ : (G.L i).doubleChart.zc.A, IsUnit (D.u (ofChartAlgebra p (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.numUnmatched d₁)) ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i').doubleChart.zc (∏ v, (G.L i').doubleChart.zc.xA v ^ (G.L i').doubleChart.zc.C.α v) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc d₁ =
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc (∏ v, (G.L i).doubleChart.zc.xA v ^ (G.L i).doubleChart.zc.C.α v) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc s₁)
end

variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]

def ExistsMovedLift : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ForallGeometricData Vp Λ kb (fun G => (ExistsMovedLiftAt G))
def ExistsCommonTubePointOfMovedLift : Prop := ExistsCloseLiftOfSimilarMoves Λ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ForallGeometricData Vp Λ kb (fun G => G.ExistsCommonLiftOnOverlaps → G.LiftsCloseOnOverlaps → (ExistsMovedLiftAt G) → (ExistsCommonTubePointAt G))
def ChartElementsCongrModUniformizer : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ForallGeometricData Vp Λ kb (fun G => (ChartElementsCongrModUniformizerAt G))
def ComponentEquationsCongrModUniformizer : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ForallGeometricData Vp Λ kb (fun G => (ComponentEquationsCongrModUniformizerAt G))
def ExistsUnitTransitions : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ForallGeometricData Vp Λ kb (fun G => (ExistsUnitTransitionsAt G))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ComponentEquations
