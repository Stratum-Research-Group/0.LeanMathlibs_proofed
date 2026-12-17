import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.ZeroSectionNeighborhoodMap
open MvPowerSeries Classical

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def uniformizerOnChart {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {j : ℕ} {F : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary kb K j} (D : MixedChartData F)
    (i : D.ι) : D.A i := (⟨D.T, D.T_mem i⟩ : D.A i) ^ D.r₀

structure CorrespondenceData (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
    (V : PointSpace Λ KV) (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t) where
  FV : EquivariantBoundaryVariety Λ KV j
  FV_X : FV.X = V
  FV_G : FV.G = F.G
  FV_π : FV.π = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π
  FV_p : FV.p = F.p
  tiltData : TiltProductData Vp Λ kb red KV t j FV
  A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb
  D : MixedChartData A.F
  tor_eq : A.c.tor = D.tor
  r₀_eq : D.r₀ = r₀
  chain : ∃ mA mB : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.PresentationFamily A.F.X, A.c.M = [mA, mB] ∧
    (∀ R, ∀ q ∈ mA.presentationsAt R, ∃ i, (∃ R₀ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (D.A i), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates R R₀) ∧ IsMixedTaylorPresentation (D.CA i) D.T q) ∧
    (∀ R, ∀ q ∈ mB.presentationsAt R, ∃ i, (∃ R₀ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (D.A i), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates R R₀) ∧ IsMixedTaylorPresentation (D.CB i) D.T q)
  ib : tiltData.Kb →ₐ[kb] A.K
  prod : TiltProductStructure tiltData A D ib
  hp : FV.p = p
  ek : IsSurjectiveReductionWithKernel p red t
  zc : D.ι → ZariskiChart p (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback FV.X FV.π) FV.X
  kap : ∀ i, KerLeKerReduction red (zc i)
  J : ∀ i, Finset (Fin (zc i).n)
  hJ : ∀ i, J i ⊆ (zc i).C.xs
  r' : D.ι → ℕ
  lab : ∀ i, Fin D.r ≃ ↥(J i) ⊕ Fin (r' i)
  nB : D.ι → ℕ
  τ : ∀ i, ZeroSectionNbhdMap (TorsorAlgebra p (zc i).C (J i) (r' i)) (nB i)
  t0 : ∀ i, IsIdentityOnZeroSection (τ i)
  add : ∀ i, IsAdditiveInFiberCoords (τ i)
  unr : ∀ i, (polynomialToTorsorAlgebra p kb (zc i).C (J i) (lab i)).FormallyUnramified
  ft : ∀ i, (residueFieldToTorsorAlgebraOfChart p ek (kap i) (J i) (r' i)).FiniteType
  sπ : ∀ i, TorsorAlgebra p (zc i).C (J i) (r' i) →+* D.A i ⧸ Ideal.span {uniformizerOnChart D i}
  tπ : ∀ i, TorsorAlgebra p (zc i).C (J i) (r' i) →+* D.A i ⧸ Ideal.span {uniformizerOnChart D i}
  sκ : ∀ i c, sπ i (residueFieldToTorsorAlgebraOfChart p ek (kap i) (J i) (r' i) c) = algebraMap kb _ c
  tκ : ∀ i c, tπ i (residueFieldToTorsorAlgebraOfChart p ek (kap i) (J i) (r' i) c) = algebraMap kb _ c
  Xmem : ∀ i a, D.X a ∈ D.A i
  sX : ∀ i a, sπ i (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p (zc i).C (J i) (lab i) a) = Ideal.Quotient.mk _ ⟨D.X a, Xmem i a⟩
  tX : ∀ i a, tπ i (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p (zc i).C (J i) (lab i) a) = Ideal.Quotient.mk _ ⟨D.X a, Xmem i a⟩
  σA : ∀ i, Fin (zc i).n ≃ Fin (D.CA i).m
  σB : ∀ i, Fin (zc i).n ≃ Fin (D.CB i).m
  θAmem : ∀ i m, (D.CA i).θ m ∈ D.A i
  θBmem : ∀ i m, (D.CB i).θ m ∈ D.A i
  sθ : ∀ i l, sπ i (torsorRadiusCoord p (zc i).C (J i) (r' i) l) = Ideal.Quotient.mk _ ⟨(D.CA i).θ (σA i l), θAmem i _⟩
  tθ : ∀ i l, tπ i (torsorRadiusCoord p (zc i).C (J i) (r' i) l) = Ideal.Quotient.mk _ ⟨(D.CB i).θ (σB i l), θBmem i _⟩
  bY : ∀ i, Fin (nB i) → D.A i
  bix : ∀ i, Fin (nB i) ↪ Fin (D.CA i).e
  b_ω : ∀ i c, ((bY i c : D.A i) : A.K) = (D.CA i).ω (bix i c)
  t_eq : ∀ i, ∃ ev : Localization.Away (τ i).h →+* D.A i ⧸ Ideal.span {uniformizerOnChart D i},
    ev.comp (τ i).baseMap = sπ i ∧ (∀ c, ev ((τ i).fiberCoord c) = Ideal.Quotient.mk _ (bY i c)) ∧ tπ i = ev.comp (τ i).tau
  inv : ∀ i, ∃ ev' : Localization.Away (τ i).h →+* D.A i ⧸ Ideal.span {uniformizerOnChart D i},
    ev'.comp (τ i).baseMap = tπ i ∧ ∀ c, ev' ((τ i).fiberCoord c) = -Ideal.Quotient.mk _ (bY i c)
  cen : ∀ ζ : TubeTiltPoint Vp A, ∃ i, ∀ a : D.A i, ∃ c : O, HasValue Vp ζ.1 a c
  RD : ∀ i (ζ : TubeTiltPoint Vp A) (P : {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t // P ∈ boundaryPoints F V}), (∀ a : D.A i, ∃ c : O, HasValue Vp ζ.1 a c) →
    (LiesOver tiltData.T.toCompletionTiltPair tiltData.ι ib ζ.1 P.1 ↔
      ∃ (j' : (zc i).S →+* WittVector p O) (τ₀ ξ : Fin (zc i).n → O) (ξe : Fin (r' i) → O)
        (ρ : TorsorAlgebra p (zc i).C (J i) (r' i) →+* O ⧸ Ideal.span {admissibleMonomial (zc i).C ξ}),
        IsChartLift (zc i) (AlgHom.id Λ KV) P.1 j' τ₀ ∧ (∀ l, l ∉ J i → ξ l = 1) ∧ (∀ e, Vp.v (ξe e) = 1) ∧
        IsAdmissible Vp (zc i).C τ₀ ξ ∧
        (∀ a, HasValue Vp ζ.1 (D.X a) (Sum.elim (fun l => ξ l.1) ξe (lab i a))) ∧
        IsReductionOnTorsorAlgebra (zc i).C (J i) j' ξ ξe (admissibleMonomial (zc i).C ξ) ρ ∧
        ∀ e (a : D.A i) (c : O), Ideal.Quotient.mk _ a = sπ i e → HasValue Vp ζ.1 a c → ρ e = Ideal.Quotient.mk _ c)
  pointTransfer : ∀ i (P : {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t // P ∈ boundaryPoints F V}) (j' : (zc i).S →+* WittVector p O) (τ₀ ξ : Fin (zc i).n → O)
    (ξe : Fin (r' i) → O) (ρ : TorsorAlgebra p (zc i).C (J i) (r' i) →+* O ⧸ Ideal.span {admissibleMonomial (zc i).C ξ})
    (β : Fin (nB i) → O) (ρB : Localization.Away (τ i).h →+* O ⧸ Ideal.span {admissibleMonomial (zc i).C ξ}),
    IsChartLift (zc i) (AlgHom.id Λ KV) P.1 j' τ₀ → IsAdmissible Vp (zc i).C τ₀ ξ → (∀ e, Vp.v (ξe e) = 1) →
    IsReductionOnTorsorAlgebra (zc i).C (J i) j' ξ ξe (admissibleMonomial (zc i).C ξ) ρ → (∀ c, Vp.v (β c) < 1) →
    IsPointOfBasicOpen (τ i) ρ (fun c => Ideal.Quotient.mk _ (β c)) ρB →
    ∃ Q : {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t // P ∈ boundaryPoints F V},
      Relation.ReflTransGen (fun Q Q' : {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t // P ∈ boundaryPoints F V} =>
        InBall (p := p) (π := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) (U := V) (AlgHom.id Λ KV) Q.1 Q'.1 (Real.toNNReal (untiltIdealNorm V Tv Q.1)) true ∨
        om Q.1 Q'.1) P Q ∧
      ∃ (jQ : (zc i).S →+* WittVector p O) (τQ : Fin (zc i).n → O), IsChartLift (zc i) (AlgHom.id Λ KV) Q.1 jQ τQ ∧
        IsAdmissible Vp (zc i).C τQ ξ ∧ IsReductionOnTorsorAlgebra (zc i).C (J i) jQ ξ ξe (admissibleMonomial (zc i).C ξ) (ρB.comp (τ i).tau)
  exOver : ∀ P : {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t // P ∈ boundaryPoints F V}, ∃ ζ : TubeTiltPoint Vp A, LiesOver tiltData.T.toCompletionTiltPair tiltData.ι ib ζ.1 P.1
  model : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W
  TvPi : ∀ R ∈ V, ∃ g, Tv R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g} ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g ^ r₀}
  αJ' : ∀ i l (hl : l ∈ J i) (P : {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t // P ∈ boundaryPoints F V}) (j' : (zc i).S →+* WittVector p O)
    (τ₀ : Fin (zc i).n → O), IsChartLift (zc i) (AlgHom.id Λ KV) P.1 j' τ₀ → Vp.v (τ₀ l) < 1 →
    (zc i).C.α l = tiltData.α (Fin.cast prod.r_eq ((lab i).symm (Sum.inl ⟨l, hl⟩)))
  coefA : ∀ i (q : LocalPresentation kb A.K), IsMixedTaylorPresentation (D.CA i) D.T q → ∀ f ∈ D.A i, HasCoeffsIn (D.A i : Set A.K) (q.τ f)
  coefB : ∀ i (q : LocalPresentation kb A.K), IsMixedTaylorPresentation (D.CB i) D.T q → ∀ f ∈ D.A i, HasCoeffsIn (D.A i : Set A.K) (q.τ f)
  coefT : ∀ i, ∀ f ∈ D.A i, HasCoeffsIn (D.A i : Set A.K) (D.tor.τ f)
  chartGerm : Fin D.r → Fin A.j
  Xw : ∀ a, ∃ w, D.X a ∈ A.F.G.pc w ∧ ∀ a', w (chartGerm a') = if a = a' then 1 else 0
  θAw : ∀ i l, ∃ w, (D.CA i).θ (σA i l) ∈ A.F.G.pc w ∧
    ∀ a', w (chartGerm a') = if (∃ h : l ∈ J i, lab i a' = Sum.inl ⟨l, h⟩) then 1 else 0

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

abbrev SpacePoint (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV]
    [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) := {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t // P ∈ boundaryPoints F V}

def CorrespondenceData.LiesOver (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (ζ : TubeTiltPoint Vp I.A) (P : SpacePoint Vp Λ t F V) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LiesOver I.tiltData.T.toCompletionTiltPair I.tiltData.ι I.ib ζ.1 P.1

def InUntiltNormBall (Vp : PerfectCompleteValuation p O) (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (P P' : SpacePoint Vp Λ t F V) : Prop :=
  InBall (p := p) (π := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) (U := V) (AlgHom.id Λ KV) P.1 P'.1 (Real.toNNReal (untiltIdealNorm V Tv P.1)) true

def CorrespondenceData.OpenMove (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (ζ ζ' : TubeTiltPoint Vp I.A) : Prop :=
  ∃ i q, (IsMixedTaylorPresentation (I.D.CA i) I.D.T q ∨ IsMixedTaylorPresentation (I.D.CB i) I.D.T q) ∧ IsOpenMove Vp (I.D.A i) q ζ.1 ζ'.1

def CorrespondenceData.TorusMove (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (ζ ζ' : TubeTiltPoint Vp I.A) : Prop :=
  ∃ i, IsOpenMove Vp (I.D.A i) I.D.tor ζ.1 ζ'.1

def IsElementaryMove (Vp : PerfectCompleteValuation p O) (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (om : UntiltPointRel Vp Λ KV t)
    (Q Q' : SpacePoint Vp Λ t F V) : Prop :=
  InUntiltNormBall Vp F V Tv Q Q' ∨ om Q.1 Q'.1
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
