import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.CorrespondenceData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.EtaleCoordsCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ReductionUniqueOfSubsetCoords (Vp : PerfectCompleteValuation p O) : Prop := ∀ {k K : Type u} [CommRing k] [Field K] [Algebra k K] {mt : ℕ} {t : Fin mt → k}
  {π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t)
  (J : Finset (Fin c.n)) (r' : ℕ) (j j' : c.S →+* WittVector p O) (τ₀ τ₀' ξ : Fin c.n → O) (ξe : Fin r' → O)
  (ρ ρ' : TorsorAlgebra p c.C J r' →+* O ⧸ Ideal.span {admissibleMonomial c.C ξ}),
  J ⊆ c.C.xs → MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → IsChartLift c (AlgHom.id k K) P j τ₀ → IsChartLift c (AlgHom.id k K) P j' τ₀' →
  IsAdmissible Vp c.C τ₀ ξ → IsReductionOnTorsorAlgebra c.C J j ξ ξe (admissibleMonomial c.C ξ) ρ → IsReductionOnTorsorAlgebra c.C J j' ξ ξe (admissibleMonomial c.C ξ) ρ' → ρ = ρ'

section
variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb]

def ChartNormEqUntiltNormPow : Prop := ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV)
    (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t) (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om),
    UntiltFieldIsValued Vp → 0 < r₀ → ∀ i (P : SpacePoint Vp Λ t F V) (j' : (I.zc i).S →+* WittVector p O) (τ₀ : Fin (I.zc i).n → O),
    IsChartLift (I.zc i) (AlgHom.id Λ KV) P.1 j' τ₀ →
    ((Vp.v (∏ l, τ₀ l ^ (I.zc i).C.α l) : NNReal) : ℝ) = untiltIdealNorm V Tv P.1 ^ r₀

def RadiusNormPowEqVarpiOfAdmissible : Prop := ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV)
    (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t) (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om),
    ∀ i (ζ : TubeTiltPoint Vp I.A) (ξ : Fin (I.zc i).n → O) (ξe : Fin (I.r' i) → O) (tt : O) (P : SpacePoint Vp Λ t F V)
    (j' : (I.zc i).S →+* WittVector p O) (τ₀ : Fin (I.zc i).n → O),
    IsChartLift (I.zc i) (AlgHom.id Λ KV) P.1 j' τ₀ → IsAdmissible Vp (I.zc i).C τ₀ ξ →
    (∀ a, HasValue Vp ζ.1 (I.D.X a) (Sum.elim (fun l => ξ l.1) ξe (I.lab i a))) → (∀ l, l ∉ I.J i → ξ l = 1) →
    (∀ e, Vp.v (ξe e) = 1) → HasValue Vp ζ.1 I.D.T tt → Vp.v tt ^ r₀ = Vp.v (admissibleMonomial (I.zc i).C ξ)

def ReductionCongModOfOpenMoveSource : Prop := ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV)
    (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t) (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om),
    ∀ i (q : LocalPresentation kb I.A.K) (ζ ζ' : TubeTiltPoint Vp I.A) (ξ : Fin (I.zc i).n → O) (ξe : Fin (I.r' i) → O) (tt : O)
    (ρ ρ' : TorsorAlgebra p (I.zc i).C (I.J i) (I.r' i) →+* O ⧸ Ideal.span {admissibleMonomial (I.zc i).C ξ}),
    IsMixedTaylorPresentation (I.D.CA i) I.D.T q → IsOpenMove Vp (I.D.A i) q ζ.1 ζ'.1 → (∀ a : I.D.A i, ∃ c : O, HasValue Vp ζ.1 a c) →
    (∀ a, HasValue Vp ζ.1 (I.D.X a) (Sum.elim (fun l => ξ l.1) ξe (I.lab i a))) → HasValue Vp ζ.1 I.D.T tt →
    (∀ e (a : I.D.A i) (c : O), Ideal.Quotient.mk _ a = I.sπ i e → HasValue Vp ζ.1 a c → ρ e = Ideal.Quotient.mk _ c) →
    (∀ e (a : I.D.A i) (c : O), Ideal.Quotient.mk _ a = I.sπ i e → HasValue Vp ζ'.1 a c → ρ' e = Ideal.Quotient.mk _ c) →
    admissibleMonomial (I.zc i).C ξ ≠ 0 →
    ∃ r : NNReal, r < 1 ∧ ∀ ϖ'' : O, ϖ'' ∣ admissibleMonomial (I.zc i).C ξ → (∀ d : O, Vp.v d ≤ r → ϖ'' ∣ tt * d) →
      CongMod ϖ'' ρ ρ'

def ReductionCongModOfOpenMoveTarget : Prop := ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV)
    (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t) (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om),
    ∀ i (q : LocalPresentation kb I.A.K) (ζ ζ' : TubeTiltPoint Vp I.A) (ξ : Fin (I.zc i).n → O) (ξe : Fin (I.r' i) → O) (tt : O)
    (ρ ρ' : TorsorAlgebra p (I.zc i).C (I.J i) (I.r' i) →+* O ⧸ Ideal.span {admissibleMonomial (I.zc i).C ξ}),
    IsMixedTaylorPresentation (I.D.CB i) I.D.T q → IsOpenMove Vp (I.D.A i) q ζ.1 ζ'.1 → (∀ a : I.D.A i, ∃ c : O, HasValue Vp ζ.1 a c) →
    (∀ a, HasValue Vp ζ.1 (I.D.X a) (Sum.elim (fun l => ξ l.1) ξe (I.lab i a))) → HasValue Vp ζ.1 I.D.T tt →
    (∀ e (a : I.D.A i) (c : O), Ideal.Quotient.mk _ a = I.tπ i e → HasValue Vp ζ.1 a c → ρ e = Ideal.Quotient.mk _ c) →
    (∀ e (a : I.D.A i) (c : O), Ideal.Quotient.mk _ a = I.tπ i e → HasValue Vp ζ'.1 a c → ρ' e = Ideal.Quotient.mk _ c) →
    admissibleMonomial (I.zc i).C ξ ≠ 0 →
    ∃ r : NNReal, r < 1 ∧ ∀ ϖ'' : O, ϖ'' ∣ admissibleMonomial (I.zc i).C ξ → (∀ d : O, Vp.v d ≤ r → ϖ'' ∣ tt * d) →
      CongMod ϖ'' ρ ρ'

def MemBallOfLiesOverSamePoint : Prop := ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV)
    (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t) (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om),
    MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → 2 ≤ r₀ → ∀ ζ P P', I.LiesOver ζ P → I.LiesOver ζ P' → InUntiltNormBall Vp F V Tv P P'

def BallStepsOfOpenMoveSource : Prop := ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV)
    (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t) (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om),
    MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → 2 ≤ r₀ →
    ∀ ζ ζ' P P' i (q : LocalPresentation kb I.A.K), IsMixedTaylorPresentation (I.D.CA i) I.D.T q → IsOpenMove Vp (I.D.A i) q ζ.1 ζ'.1 →
      I.LiesOver ζ P → I.LiesOver ζ' P' → Relation.ReflTransGen (IsElementaryMove Vp F V Tv om) P P'

def BallStepsOfOpenMoveTarget : Prop := ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV)
    (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t) (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om),
    MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → 2 ≤ r₀ →
    ∀ ζ ζ' P P' i (q : LocalPresentation kb I.A.K), IsMixedTaylorPresentation (I.D.CB i) I.D.T q → IsOpenMove Vp (I.D.A i) q ζ.1 ζ'.1 →
      I.LiesOver ζ P → I.LiesOver ζ' P' → Relation.ReflTransGen (IsElementaryMove Vp F V Tv om) P P'

def ExistsLiftMoveOfMemBall : Prop := ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV)
    (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t) (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om),
    MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ → 2 ≤ r₀ →
    ∀ P P', InUntiltNormBall Vp F V Tv P P' → ∃ ζ ζ', I.LiesOver ζ P ∧ I.LiesOver ζ' P' ∧ I.OpenMove ζ ζ'

def MoveRelRealizedByTorusSteps {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb]
    {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
    {Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t} (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) : Prop :=
  ∀ P P' : SpacePoint Vp Λ t F V, om P.1 P'.1 → ∃ (i : I.D.ι) (j' : (I.zc i).S →+* WittVector p O) (τ₀ ξ : Fin (I.zc i).n → O)
    (ξe : Fin (I.r' i) → O) (ρ : TorsorAlgebra p (I.zc i).C (I.J i) (I.r' i) →+* O ⧸ Ideal.span {admissibleMonomial (I.zc i).C ξ})
    (β : Fin (I.nB i) → O) (ρB : Localization.Away (I.τ i).h →+* O ⧸ Ideal.span {admissibleMonomial (I.zc i).C ξ}) (Q : SpacePoint Vp Λ t F V),
    IsChartLift (I.zc i) (AlgHom.id Λ KV) P.1 j' τ₀ ∧ (∀ l, l ∉ I.J i → ξ l = 1) ∧
    (∀ e, Vp.v (ξe e) = 1) ∧ IsAdmissible Vp (I.zc i).C τ₀ ξ ∧
    IsReductionOnTorsorAlgebra (I.zc i).C (I.J i) j' ξ ξe (admissibleMonomial (I.zc i).C ξ) ρ ∧ (∀ c, Vp.v (β c) < 1) ∧
    IsPointOfBasicOpen (I.τ i) ρ (fun c => Ideal.Quotient.mk _ (β c)) ρB ∧
    (∃ (jQ : (I.zc i).S →+* WittVector p O) (τQ : Fin (I.zc i).n → O),
      IsChartLift (I.zc i) (AlgHom.id Λ KV) Q.1 jQ τQ ∧
      IsAdmissible Vp (I.zc i).C τQ ξ ∧ IsReductionOnTorsorAlgebra (I.zc i).C (I.J i) jQ ξ ξe (admissibleMonomial (I.zc i).C ξ) (ρB.comp (I.τ i).tau)) ∧
    ∃ ζQ ζ' : TubeTiltPoint Vp I.A, (∀ a : I.D.A i, ∃ c : O, HasValue Vp ζQ.1 a c) ∧
      (∀ a, HasValue Vp ζQ.1 (I.D.X a) (Sum.elim (fun l => ξ l.1) ξe (I.lab i a))) ∧
      I.LiesOver ζQ Q ∧ I.LiesOver ζ' P' ∧ Relation.ReflTransGen I.TorusMove ζQ ζ'

def ExistsTorusMovesOfMoveRel : Prop := ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV)
    (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t) (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om),
    MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → 2 ≤ r₀ → MoveRelRealizedByTorusSteps I →
    ∀ P P', om P.1 P'.1 → ∃ ζ ζ', I.LiesOver ζ P ∧ I.LiesOver ζ' P' ∧
      Relation.ReflTransGen (fun y y' => I.OpenMove y y' ∨ I.TorusMove y y') ζ ζ'

def FiberConnectedByOpenAndTorusMoves : Prop := ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV)
    (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t) (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om),
    MonicPolynomialsHaveRoots Vp → UntiltFieldIsValued Vp → 2 ≤ r₀ →
    ∀ ζ ζ' P i, I.LiesOver ζ P → I.LiesOver ζ' P → SameReductionOn Vp (I.D.A i) ζ.1 ζ'.1 →
      Relation.ReflTransGen (fun y y' => I.OpenMove y y' ∨ I.TorusMove y y') ζ ζ'

def MemPtsOfMemBoundaryTubeNoetherian [IsNoetherianRing Λ] : Prop := ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
    (V : PointSpace Λ KV) (Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t) (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om),
    MonicPolynomialsHaveRoots Vp → ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (Ph : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ I.tiltData.Kh t) (w : LocalSeminorm Λ I.tiltData.Kh), IsImageUntiltPoint P Ph → Ph.LiesOver w →
      w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube I.tiltData.T.F I.tiltData.T.F.X → P ∈ boundaryPoints (Vp := Vp) (t := t) F V

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
