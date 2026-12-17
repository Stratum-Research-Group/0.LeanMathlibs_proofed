import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

abbrev LinkedChart.CoordAlgebra (L : LinkedChart TD ek F₀ N X' V) : Type u := TorsorAlgebra p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched

def LinkedChart.IsReductionOf (L : LinkedChart TD ek F₀ N X' V) {C : Type u} [CommRing C] (f : C) (x : Fin TD.r → C)
    (u : L.CoordAlgebra →+* C ⧸ Ideal.span {f}) (φ : C →+* O) (j : L.tauData.c.S →+* WittVector p O) : Prop :=
  (∀ (s : L.tauData.c.S) (c : C), Ideal.Quotient.mk _ c = u (ofChartRing p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (L.eS s)) →
    φ c - WittVector.constantCoeff (j s) ∈ Ideal.span {φ f}) ∧
  (∀ k (hk : k ∈ L.doubleChart.P.I) (c : C),
    Ideal.Quotient.mk _ c = u (torsorVar p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (L.doubleChart.P.componentLabel k)) →
    ∃ la : O, la * WittVector.constantCoeff (j (L.eS.symm (L.doubleChart.zc.C.coord (L.doubleChart.P.μ ⟨k, hk⟩).1))) = φ (x k) ∧
      φ c - la ∈ Ideal.span {φ f}) ∧
  ∀ k, k ∉ L.doubleChart.P.I → ∀ c : C, Ideal.Quotient.mk _ c = u (torsorVar p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (L.doubleChart.P.componentLabel k)) →
    φ c - φ (x k) ∈ Ideal.span {φ f}

structure LinkedChartGeometry (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (KY : Type u) [Field KY] [Algebra kb KY] where
  m : ℕ
  L : Fin m → LinkedChart TD ek F₀ N X' V
  r : ∀ a' a, Matrix (Fin (L a').tauData.cB.n) (Fin (L a).tauData.cB.n) (L a').doubleChart.D.Rb
  M'' : ℕ
  rho : IsTransitionMatrixFamily L r M''
  ib : TD.Kb →ₐ[kb] KY
  β : ∀ a, Fin (L a).tauData.cB.n → KY
  A : Fin m → Subalgebra kb KY
  chart : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (A a)
  hRb : ∀ a (x : (L a).doubleChart.D.Rb), ib (x : TD.Kb) ∈ A a
  hβ : ∀ a' a c, β a c ∈ A a'
  XA : ∀ a, Fin TD.r → A a
  hXA : ∀ a k, (XA a k : KY) = ib (TD.tiltCoord k)
  πA : ∀ a, A a
  hπA : ∀ a, (πA a : KY) = ib ((L a).doubleChart.D.πRb : TD.Kb) ∧ πA a = ∏ k, XA a k ^ TD.α k
  hprime : ∀ a, ∀ R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (A a), ∀ k, ∃ h : ib (TD.tiltCoord k) ∈ R, Prime (⟨_, h⟩ : R) ∨ IsUnit (⟨_, h⟩ : R)
  bY : ∀ a, Fin (L a).tauData.cB.n → A a
  hbY : ∀ a' i, (bY a' i : KY) = ∑ a, ∑ c, ib (r a' a i c : TD.Kb) * β a c
  sE : ∀ a, (L a).CoordAlgebra →+* A a ⧸ Ideal.span {πA a}
  tE : ∀ a, (L a).CoordAlgebra →+* A a ⧸ Ideal.span {πA a}
  hsE : ∀ a e (x : (L a).doubleChart.D.Rb), Ideal.Quotient.mk _ x = (L a).doubleChart.q e →
    sE a e = Ideal.Quotient.mk _ ⟨ib (x : TD.Kb), hRb a x⟩
  pte : MonicPolynomialsHaveRoots Vp → ∀ a (φ : A a →+* O), φ (πA a) ≠ 0 → Vp.v (φ (πA a)) < 1 →
    ∀ (j : (L a).tauData.c.S →+* WittVector p O) (τ : Fin (L a).tauData.c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp (L a).tauData.c.C j τ →
    Vp.v (φ (πA a)) = Vp.v (∏ i, τ i ^ (L a).tauData.c.C.α i) → (L a).IsReductionOf (πA a) (XA a) (sE a) φ j →
    ∀ jb : (L a).tauData.cB.S →+* WittVector p O,
      IsMoveLift Vp (L a).tauData.cB.C N (j.comp (L a).tauData.B.L.Φ) (fun c => φ (bY a c)) jb → IsDistinguished Vp (jb ((L a).tauData.cB.C.definingEquation p)) →
      ∃ (jQ : (L a).tauData.c.S →+* WittVector p O) (τQ : Fin (L a).tauData.c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp (L a).tauData.c.C jQ τQ ∧
        IsSimilar Vp (L a).tauData.cB.C N jb (jQ.comp (L a).tauData.B.L.Φ) (fun v => j ((L a).tauData.B.v v)) (fun v => jQ ((L a).tauData.B.v v))
          (Vp.v (∏ i, τ i ^ (L a).tauData.c.C.α i)) ∧
        (L a).IsReductionOf (πA a) (XA a) (tE a) φ jQ

variable {KY : Type u} [Field KY] [Algebra kb KY] (G : LinkedChartGeometry TD ek F₀ N X' V KY)

def LiftsAlong {E : Type u} [CommRing E] {A R : Subalgebra kb KY} (h : A ≤ R) (f : A) (u : E →+* A ⧸ Ideal.span {f})
    (g : R) (u' : E →+* R ⧸ Ideal.span {g}) : Prop :=
  ∀ (e : E) (c : A), Ideal.Quotient.mk _ c = u e → u' e = Ideal.Quotient.mk _ ⟨c, h c.2⟩

def LinkedChartGeometry.ExistsCommonLiftOnOverlaps : Prop :=
  ∀ i i' (R : Subalgebra kb KY) (hi : G.A i ≤ R) (hi' : G.A i' ≤ R), R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i) →
    R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i') → ∀ φ : R →+* O, φ ⟨G.πA i, hi (G.πA i).2⟩ ≠ 0 → Vp.v (φ ⟨G.πA i, hi (G.πA i).2⟩) < 1 →
    ∃ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j : (G.L i).tauData.c.S →+* WittVector p O) (τ : Fin (G.L i).tauData.c.n → O)
      (j' : (G.L i').tauData.c.S →+* WittVector p O) (τ' : Fin (G.L i').tauData.c.n → O), P ∈ untiltTube X'.F V ∧
      IsChartLift (G.L i).tauData.c (AlgHom.id Λ KV) P j τ ∧ IsChartLift (G.L i').tauData.c (AlgHom.id Λ KV) P j' τ' ∧
      Vp.v (φ ⟨G.πA i, hi (G.πA i).2⟩) = Vp.v (∏ c, τ c ^ (G.L i).tauData.c.C.α c) ∧
      (G.L i).IsReductionOf (G.πA i) (G.XA i) (G.sE i) (φ.comp (Subalgebra.inclusion hi).toRingHom) j ∧
      (G.L i').IsReductionOf (G.πA i') (G.XA i') (G.sE i') (φ.comp (Subalgebra.inclusion hi').toRingHom) j'

def LinkedChartGeometry.TranslationCoordsTransitionAt : Prop :=
  ∀ i i' (R : Subalgebra kb KY) (hi : G.A i ≤ R) (hi' : G.A i' ≤ R), R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i) →
    R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i') → ∀ (u : (G.L i).CoordAlgebra →+* R ⧸ Ideal.span {(⟨G.πA i, hi (G.πA i).2⟩ : R)}),
    LiftsAlong hi (G.πA i) (G.sE i) _ u → ∀ (d : (G.L i).tauData.c.S)
      (Jn : Matrix (Fin (G.L i').tauData.cB.n) (Fin (G.L i).tauData.cB.n) (G.L i).tauData.c.S) (m : ℕ),
    IsBaseTransitionMatrix (G.L i).tauData (G.L i').tauData d Jn m → IsUnit (u (ofChartRing p _ _ _ ((G.L i).eS d))) → ∀ c',
    u (ofChartRing p _ _ _ ((G.L i).eS d)) ^ m * Ideal.Quotient.mk _ ⟨G.bY i' c', hi' (G.bY i' c').2⟩ =
      ∑ c, u (ofChartRing p _ _ _ ((G.L i).eS (Jn c' c))) * Ideal.Quotient.mk _ ⟨G.bY i c, hi (G.bY i c).2⟩

def LinkedChartGeometry.LiftsCloseOnOverlaps : Prop :=
  ∀ i i' (R : Subalgebra kb KY) (hi : G.A i ≤ R) (hi' : G.A i' ≤ R), R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i) →
    R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i') → ∀ φ : R →+* O, φ ⟨G.πA i, hi (G.πA i).2⟩ ≠ 0 → Vp.v (φ ⟨G.πA i, hi (G.πA i).2⟩) < 1 →
    ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j : (G.L i).tauData.c.S →+* WittVector p O) (τ : Fin (G.L i).tauData.c.n → O)
      (j' : (G.L i').tauData.c.S →+* WittVector p O) (τ' : Fin (G.L i').tauData.c.n → O), P ∈ untiltTube X'.F V →
      IsChartLift (G.L i).tauData.c (AlgHom.id Λ KV) P j τ → IsChartLift (G.L i').tauData.c (AlgHom.id Λ KV) P j' τ' →
      Vp.v (φ ⟨G.πA i, hi (G.πA i).2⟩) = Vp.v (∏ c, τ c ^ (G.L i).tauData.c.C.α c) →
      (G.L i).IsReductionOf (G.πA i) (G.XA i) (G.sE i) (φ.comp (Subalgebra.inclusion hi).toRingHom) j →
      BaseMovesClose (G.L i).tauData (G.L i').tauData j j' (fun c => φ ⟨G.bY i c, hi (G.bY i c).2⟩)
        (fun c => φ ⟨G.bY i' c, hi' (G.bY i' c).2⟩) (Vp.v (∏ c, τ c ^ (G.L i).tauData.c.C.α c))

def LinkedChartGeometry.CompatibleOnOverlaps (w : ∀ a, (G.L a).CoordAlgebra →+* G.A a ⧸ Ideal.span {G.πA a}) : Prop :=
  ∀ i i' (R : Subalgebra kb KY) (hi : G.A i ≤ R) (hi' : G.A i' ≤ R), R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i) →
    R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i') → ¬ IsUnit (⟨G.πA i, hi (G.πA i).2⟩ : R) →
    ∀ (u : (G.L i).CoordAlgebra →+* R ⧸ Ideal.span {(⟨G.πA i, hi (G.πA i).2⟩ : R)})
      (u' : (G.L i').CoordAlgebra →+* R ⧸ Ideal.span {(⟨G.πA i, hi (G.πA i).2⟩ : R)}),
    LiftsAlong hi (G.πA i) (w i) _ u → LiftsAlong hi' (G.πA i') (w i') _ u' →
    DefineSamePoint (G.L i).doubleChart.zc (G.L i').doubleChart.zc (G.L i).doubleChart.P.J (G.L i').doubleChart.P.J (G.L i).doubleChart.P.componentLabel (G.L i').doubleChart.P.componentLabel u u'
end

def ForallGeometricData (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]
    (Q : ∀ {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
      [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV}
      {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}
      {KY : Type u} [Field KY] [Algebra kb KY], LinkedChartGeometry TD ek F₀ N X' V KY → Prop) : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV] [Algebra Λ KV]
    [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (KY : Type u) [Field KY] [Algebra kb KY]
    (G : LinkedChartGeometry TD ek F₀ N X' V KY),
    ExistsWittBase p red t → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t →
    FV.X = V → FV.G = X'.F.G → FV.π = pullback X'.F.X X'.F.π → FV.p = p → 1 ≤ N → F₀.p = p →
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp kb →
    StandingHypotheses p F₀ X' V Vp N → Q G

variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]

def ExistsLiesUnder : Prop := ForallGeometricData Vp Λ kb (fun G => G.ExistsCommonLiftOnOverlaps)

def BasisConditionOfLiesUnder : Prop := IdentityPrincipleOnDVRLikePoints.{u, u} Vp kb → BaseMovesCloseUnique Λ → BaseMovesCloseSymmTrans Λ → LiesUnderOfAgree Vp Λ kb →
  ForallGeometricData Vp Λ kb (fun G => G.ExistsCommonLiftOnOverlaps → G.TranslationCoordsTransitionAt)

def GluingConditionOfBasis : Prop := ExistsLocalBaseTransition Λ → ForallGeometricData Vp Λ kb (fun G => G.TranslationCoordsTransitionAt → G.LiftsCloseOnOverlaps)

def CompatibleAtBaseMap : Prop := ForallGeometricData Vp Λ kb (fun G => G.CompatibleOnOverlaps G.sE)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
