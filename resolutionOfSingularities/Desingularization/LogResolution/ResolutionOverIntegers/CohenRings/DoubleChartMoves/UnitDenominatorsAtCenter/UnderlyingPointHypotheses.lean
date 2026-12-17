import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField)

def AgreesModP {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
    [CommRing kb] [Field Kb] [Algebra kb Kb] (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (φ : D.Rb →+* O) (τ : D.S →+* O) : Prop :=
  ∀ (x : D.Rb) (s : D.S), Ideal.Quotient.mk _ s = D.ιb x → τ s = φ x

def ExistsTiltPointOfPoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (φ : D.Rb →+* O), φ D.πRb ≠ 0 → Vp.v (φ D.πRb) < 1 →
  ∃ τ : D.S →+* O, AgreesModP D φ τ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint Vp D.C τ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C τ = φ D.πRb

def ExistsUntiltPointOfTiltPoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ K κ Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [Field Kb] [Algebra κ Kb] (red : Λ →+* κ) {m : ℕ}
  (t : Fin m → Λ), ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp →
  ∀ (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (τ : D.S →+* O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint Vp D.C τ →
    ∃ (P : UntiltPoint Vp Λ K t) (j : D.S →+* WittVector p O), D.IsChartLift Vp P j ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C j τ

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def StandingGeometricHypotheses (Vp : PerfectCompleteValuation p O) {Λ kb : Type u} [CommRing Λ] [Field kb] [CharP kb p] (red : Λ →+* kb) {mt : ℕ}
    (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
    [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) : Prop :=
  ExistsWittBase p red t ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t ∧
    FV.X = V ∧ FV.G = X'.F.G ∧ FV.π = pullback X'.F.X X'.F.π ∧ FV.p = p ∧ 1 ≤ N ∧ F₀.p = p ∧
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) ∧ MonicPolynomialsHaveRoots Vp ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp kb ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.StandingHypotheses p F₀ X' V Vp N
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsCorrespondingLiftOnSecondChart : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [Field kb] (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] (l : ℕ) (FV : EquivariantBoundaryVariety Λ KV l)
  (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (CD CD' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (φ : CD.D.Rb →+* O)
  (φ' : CD'.D.Rb →+* O),
  MonicPolynomialsHaveRoots Vp → ExistsWittBase p red t →
  ((CD.D.πRb : TD.Kb) = ∏ k, TD.tiltCoord k ^ TD.α k) → ((CD'.D.πRb : TD.Kb) = ∏ k, TD.tiltCoord k ^ TD.α k) →
  (∀ (x : CD.D.Rb) (x' : CD'.D.Rb), (x : TD.Kb) = (x' : TD.Kb) → φ x = φ' x') → φ CD.D.πRb ≠ 0 →
  Vp.v (φ CD.D.πRb) < 1 →
  ∀ (τ : CD.D.S →+* O) (P : UntiltPoint Vp Λ TD.Kh t) (j : CD.D.S →+* WittVector p O), AgreesModP CD.D φ τ →
    CD.D.IsChartLift Vp P j → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp CD.D.C j τ →
    ∀ τ' : CD'.D.S →+* O, AgreesModP CD'.D φ' τ' →
      ∃ j' : CD'.D.S →+* WittVector p O, CD'.D.IsChartLift Vp P j' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp CD'.D.C j' τ'

def IsRestriction {Vp : PerfectCompleteValuation p O} {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {m : ℕ}
    {t : Fin m → Λ} (ι : K →ₐ[Λ] K') (P' : UntiltPoint Vp Λ K' t) (P : UntiltPoint Vp Λ K t) : Prop :=
  ∃ h : P.ξ = P'.ξ, (∀ x ∈ P.R, ι x ∈ P'.R) ∧
    ∀ x (hx : x ∈ P.R) (hx' : ι x ∈ P'.R), (P.η ⟨x, hx⟩ : UntiltField Vp P.ξ) = cast (congrArg (UntiltField Vp) h.symm) (P'.η ⟨ι x, hx'⟩)

def ReadingHypotheses {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {mt : ℕ}
    {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
    [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t}
    {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (φ : L.doubleChart.D.Rb →+* O) (τ : L.doubleChart.D.S →+* O) (Ph : UntiltPoint Vp Λ TD.Kh t)
    (j : L.doubleChart.D.S →+* WittVector p O) (P : UntiltPoint Vp Λ KV t) : Prop :=
  StandingGeometricHypotheses Vp red t FV F₀ N X' V ∧ ((L.doubleChart.D.πRb : TD.Kb) = ∏ k, TD.tiltCoord k ^ TD.α k) ∧ φ L.doubleChart.D.πRb ≠ 0 ∧
    Vp.v (φ L.doubleChart.D.πRb) < 1 ∧ AgreesModP L.doubleChart.D φ τ ∧ L.doubleChart.D.IsChartLift Vp Ph j ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp L.doubleChart.D.C j τ ∧
    IsRestriction TD.ι Ph P ∧ P.R ∈ V ∧ ∀ a ∈ L.doubleChart.zc.A, a ∈ P.R

def ForallLinkedCharts (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]
    (Q : ∀ {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
      [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV}
      {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV}
      {V : PointSpace Λ KV} (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (φ : L.doubleChart.D.Rb →+* O) (τ : L.doubleChart.D.S →+* O) (Ph : UntiltPoint Vp Λ TD.Kh t)
      (j : L.doubleChart.D.S →+* WittVector p O) (P : UntiltPoint Vp Λ KV t), Prop) : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV]
    [Algebra Λ KV] [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (φ : L.doubleChart.D.Rb →+* O)
    (τ : L.doubleChart.D.S →+* O) (Ph : UntiltPoint Vp Λ TD.Kh t) (j : L.doubleChart.D.S →+* WittVector p O) (P : UntiltPoint Vp Λ KV t),
    ReadingHypotheses L φ τ Ph j P → Q L φ τ Ph j P

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
    {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ}
    {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t}
    {N : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

def RestrictionMemTubeAt (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (P : UntiltPoint Vp Λ KV t) : Prop :=
  P ∈ untiltTube X'.F V ∧ ∃ R ∈ V, IsCenter P R ∧ R ∈ spec L.tauData.c.A

def ReadsChartRingAt (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (φ : L.doubleChart.D.Rb →+* O) (P : UntiltPoint Vp Λ KV t) : Prop :=
  ∀ (jV : L.tauData.c.S →+* WittVector p O) (τV : Fin L.tauData.c.n → O), IsChartLift L.tauData.c (AlgHom.id Λ KV) P jV τV →
    Vp.v (φ L.doubleChart.D.πRb) = Vp.v (∏ i, τV i ^ L.tauData.c.C.α i) ∧
    ∀ (s : L.tauData.c.S) (a : L.doubleChart.zc.A) (xb : L.doubleChart.D.Rb), reductionModPMonomial L.doubleChart.zc a = Ideal.Quotient.mk _ (L.eS s) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CorrespondModUniformizer TD L.doubleChart.g L.doubleChart.hb (TD.ι (a : KV)) xb →
      φ xb - WittVector.constantCoeff (jV s) ∈ Ideal.span {φ L.doubleChart.D.πRb}

def ReadsUnitPartAt (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (φ : L.doubleChart.D.Rb →+* O) (P : UntiltPoint Vp Λ KV t) : Prop :=
  ∀ (jV : L.tauData.c.S →+* WittVector p O) (τV : Fin L.tauData.c.n → O), IsChartLift L.tauData.c (AlgHom.id Λ KV) P jV τV →
    (∀ i, jV (L.tauData.c.C.coord i) = WittVector.teichmuller p (τV i)) →
    ∀ k (hk : k ∈ L.doubleChart.P.I) (xb xk : L.doubleChart.D.Rb), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CorrespondModUniformizer TD L.doubleChart.g L.doubleChart.hb ((L.doubleChart.P.lam k : L.doubleChart.D.R) : TD.Kh) xb →
      (xk : TD.Kb) = TD.tiltCoord k →
      ∃ la : O, la * WittVector.constantCoeff (jV (L.eS.symm (L.doubleChart.zc.C.coord (L.doubleChart.P.μ ⟨k, hk⟩).1))) = φ xk ∧
        φ xb - la ∈ Ideal.span {φ L.doubleChart.D.πRb}
end

variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]

def RestrictionMemTube : Prop := ForallLinkedCharts Vp Λ kb (fun L _ _ _ _ P => RestrictionMemTubeAt L P)

def ReadsChartRing : Prop := ForallLinkedCharts Vp Λ kb (fun L φ _ _ _ P => ReadsChartRingAt L φ P)

def ReadsUnitPart : Prop := ForallLinkedCharts Vp Λ kb (fun L φ _ _ _ P => ReadsUnitPartAt L φ P)

def ExistsRestriction : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [Field kb] (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] (l : ℕ) (FV : EquivariantBoundaryVariety Λ KV l)
  (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (CD CD' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (Ph : UntiltPoint Vp Λ TD.Kh t)
  (j : CD.D.S →+* WittVector p O) (j' : CD'.D.S →+* WittVector p O), CD.D.IsChartLift Vp Ph j → CD'.D.IsChartLift Vp Ph j' →
  ∃ P : UntiltPoint Vp Λ KV t, IsRestriction TD.ι Ph P ∧ P.R ∈ FV.X ∧ (∀ a ∈ CD.zc.A, a ∈ P.R) ∧ ∀ a ∈ CD'.zc.A, a ∈ P.R

def UnderlyingPointExistsOfReadings [IsLocalRing Λ] : Prop := ExistsTiltPointOfPoint.{u} → ExistsUntiltPointOfTiltPoint.{u} → ExistsCorrespondingLiftOnSecondChart.{u} → ExistsRestriction.{u} → RestrictionMemTube Vp Λ kb →
  ReadsChartRing Vp Λ kb → ReadsUnitPart Vp Λ kb → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ExistsLiesUnder Vp Λ kb

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint
