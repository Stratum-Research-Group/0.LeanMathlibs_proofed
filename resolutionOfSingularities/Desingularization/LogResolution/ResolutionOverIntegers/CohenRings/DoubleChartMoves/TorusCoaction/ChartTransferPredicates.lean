import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DictionaryWithBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedLocalExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousInvolutionAndDescent
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.ZeroSectionNeighborhoodMap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
  Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (UntiltFieldIsValued)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsOpenMoveToPointOfBasicOpen (Vp : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [Field κ] [CharP κ p] : Prop :=
  ∀ (red : Λ →+* κ) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV]
    [Algebra Λ KV] [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (r' : ℕ) (R : Subalgebra Λ KV)
    (D : GradedLocalExpansionDataAt p F₀ N X' V Vp r' R),
    1 ≤ N → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) →
    ExistsWittBase p red t → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ → UntiltFieldIsValued Vp →
    ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j : D.c.S →+* WittVector p O) (τ₀ ξ : Fin D.c.n → O) (ξe : Fin r' → O) (ϖ : O)
      (ρ : TorsorCoordRing p D.c.C r' →+* O ⧸ Ideal.span {ϖ}) (β : Fin D.cB.n → O)
      (ρB : Localization.Away D.τL.h →+* O ⧸ Ideal.span {ϖ}),
      P ∈ boundaryPoints X'.F V → ϖ = admissibleMonomial D.c.C ξ → IsChartLift D.c (AlgHom.id Λ KV) P j τ₀ → IsAdmissible Vp D.c.C τ₀ ξ →
      (∀ e, Vp.v (ξe e) = 1) → IsReduction D.c.C j ξ ξe ϖ ρ → (∀ b, Vp.v (β b) < 1) → IsMovePoint D.τL ρ β ρB →
      ∃ Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t, Q ∈ boundaryPoints X'.F V ∧ IsMove (some N) X' P Q true ∧
        ∃ (jQ : D.c.S →+* WittVector p O) (τQ : Fin D.c.n → O),
          IsChartLift D.c (AlgHom.id Λ KV) Q jQ τQ ∧ IsAdmissible Vp D.c.C τQ ξ ∧ IsReduction D.c.C jQ ξ ξe ϖ (ρB.comp D.τL.tau)

def LiftsTransferAlongChartIso (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {π₁ π₂ : IdealSheaf Λ KV} {U₁ U₂ : PointSpace Λ KV}
    (c₁ : ZariskiChart p π₁ U₁) (c₂ : ZariskiChart p π₂ U₂) (e : c₂.S ≃+* c₁.S) (hn : c₂.n = c₁.n),
    (∀ i, e (c₂.C.coord i) = c₁.C.coord (Fin.cast hn i)) → (∀ i, c₁.C.α (Fin.cast hn i) = c₂.C.α i) →
    (∀ i, i ∈ c₂.C.xs ↔ Fin.cast hn i ∈ c₁.C.xs) → c₂.A = c₁.A →
    (∀ (a : c₂.A) (a' : c₁.A) (s : c₂.S), (a : KV) = a' → c₂.fch.ι a = Ideal.Quotient.mk _ s →
      c₁.fch.ι a' = Ideal.Quotient.mk _ (e s)) →
    (∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j : c₁.S →+* WittVector p O) (τ : Fin c₁.n → O),
      IsChartLift c₁ (AlgHom.id Λ KV) P j τ ↔
        IsChartLift c₂ (AlgHom.id Λ KV) P (j.comp e.toRingHom) (fun i => τ (Fin.cast hn i))) ∧
    (∀ τ ξ : Fin c₁.n → O, IsAdmissible Vp c₁.C τ ξ ↔ IsAdmissible Vp c₂.C (fun i => τ (Fin.cast hn i)) (fun i => ξ (Fin.cast hn i))) ∧
    ∀ ξ : Fin c₁.n → O, admissibleMonomial c₁.C ξ = admissibleMonomial c₂.C (fun i => ξ (Fin.cast hn i))

def ReductionTransferToTorsorAlgebra (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (TD : TiltProductData Vp Λ kb red KV t l FV)
    (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV)
    (L : LinkedChart TD ek F₀ N X' V)
    (pr : TorsorCoordRing p L.tauData.c.C L.doubleChart.P.numUnmatched →+* Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched)
    (ε : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched ≃+* L.CoordAlgebra),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsStandardProjection p L.tauData.c.C L.doubleChart.P.numUnmatched pr → L.IsChartTransport ε →
    ∀ (j' : L.doubleChart.zc.S →+* WittVector p O) (ξ : Fin L.doubleChart.zc.n → O) (ξe : Fin L.doubleChart.P.numUnmatched → O) (ϖ : O)
      (ρ : L.CoordAlgebra →+* O ⧸ Ideal.span {ϖ}),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsReductionOnTorsorAlgebra L.doubleChart.zc.C L.doubleChart.P.J j' ξ ξe ϖ ρ →
      IsReduction L.tauData.c.C (j'.comp L.eS.toRingHom) (fun i => ξ (Fin.cast L.hn i)) ξe ϖ (ρ.comp (ε.toRingHom.comp pr))

def ReductionTransferFromTorsorAlgebra (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (TD : TiltProductData Vp Λ kb red KV t l FV)
    (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV)
    (L : LinkedChart TD ek F₀ N X' V)
    (pr : TorsorCoordRing p L.tauData.c.C L.doubleChart.P.numUnmatched →+* Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched)
    (ε : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched ≃+* L.CoordAlgebra) (τ : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n)
    (prh : Localization.Away L.tauData.τL.h →+* Localization.Away τ.h),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsStandardProjection p L.tauData.c.C L.doubleChart.P.numUnmatched pr → L.IsChartTransport ε → (∀ e, τ.tau (ε (pr e)) = prh (L.tauData.τL.tau e)) →
    ∀ (jQ : L.tauData.c.S →+* WittVector p O) (ξ : Fin L.doubleChart.zc.n → O) (ξe : Fin L.doubleChart.P.numUnmatched → O) (ϖ : O)
      (ρB : Localization.Away τ.h →+* O ⧸ Ideal.span {ϖ}),
      IsReduction L.tauData.c.C jQ (fun i => ξ (Fin.cast L.hn i)) ξe ϖ ((ρB.comp prh).comp L.tauData.τL.tau) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsReductionOnTorsorAlgebra L.doubleChart.zc.C L.doubleChart.P.J (jQ.comp L.eS.symm.toRingHom) ξ ξe ϖ (ρB.comp τ.tau)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
