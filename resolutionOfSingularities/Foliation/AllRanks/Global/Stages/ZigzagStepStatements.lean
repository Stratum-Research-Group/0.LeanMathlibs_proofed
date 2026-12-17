import Foliation.AllRanks.Global.Stages.ZigzagAtNextStage
import Foliation.AllRanks.Global.Stages.ZigzagInvariants

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Polynomial

universe u

theorem nextSystem_zigzagClause_of_zigzagNextStage {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E)
    (hZ : ZigzagNextStage Good)
    (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K)
    (hctx : StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c) (w N : ℕ) (hw : 1 ≤ w) (hN : 1 ≤ N)
    (hcov : HasChartInputCoverOnClass.{u} v w N) (he : e = w * N) (hJs : ChartIdealIsGluedRees K sys v j N) (sys' : StageSystem K CS n)
    (hP : ∀ a', ∃ a, sys.pair a = sys'.pair a' ∧ IsPiece K sys v w N j a (sys'.datum a')) (hA : MembersAreStages K P sys') :
    FibreProductEtaleRefinements K sys' := by
  intro a a' σ P'' hP''
  obtain ⟨b, hb, hpb⟩ := hP a
  obtain ⟨b', hb', hpb'⟩ := hP a'
  exact hZ K F X π V Y CS P Yi sys v j e N' c hctx w N hw hN hcov he hJs b b' _ _ (sys'.datum a) (sys'.datum a') hb hb'
    hpb hpb' (hA a) (hA a') σ P'' hP''

section Trans

variable {T T1 : Type u} [CommRing T] [CommRing T1]

def idealOnClass (n0 : ℕ) (v : List ℚ) [IsLocalRing T] (D : PointedDatum.{u, u} T) (e : ℚ) : Ideal D.M := by
  classical
  exact if EquivInvariantPair (D.n, D.Δ.invariantAt D.pointIdeal) (n0, v) then D.Δ.terminalReesAt D.pointIdeal e else ⊤

def BelowClass (a b : ℕ × List ℚ) : Prop :=
  ∃ kk kk' : ℕ, a.1 + kk = b.1 + kk' ∧ InvariantLexLt (List.replicate kk (1 : ℚ) ++ a.2) (List.replicate kk' (1 : ℚ) ++ b.2)

def IsChartTransform (ι : T →+* T1) (n0 : ℕ) (v : List ℚ) (w N : ℕ) (D : PointedDatum.{u, u} T) (y : T1) (D1 : PointedDatum.{u, u} T1) :
    Prop :=
  D1.n = D.n ∧ ∃ (h : D.M) (Dh : Fin D.Δ.rank → IntDerivation (Localization.Away h)),
    IsUnit (ι (D.π h)) ∧ D.Δ.CompatibleDerivations (algebraMap D.M (Localization.Away h)) Dh ∧
    ∃ (vc : List ℚ) (ci : BlowupChartData (Localization.Away h) D.Δ.rank), EquivInvariantPair (D.n, vc) (n0, v) ∧
      ci.ChartHypotheses (D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh) rfl vc ∧ ci.denominator = w ∧ ci.exponent = N ∧
      ∃ (Dt : Fin D.Δ.rank → IntDerivation ci.AdjoinRadicalAway) (D1' : DerivationDatum ci.chartRing) (ε : ci.chartRing ≃+* D1.M) (hr : D1.Δ.rank = D1'.rank),
        ci.IsActionExtension (D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh) rfl Dt ∧
        ci.IsChartDatum (D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh) rfl Dt D1' ∧
        (∀ i f, D1.Δ.derivation (Fin.cast hr.symm i) (ε f) = ε (D1'.derivation i f)) ∧
        D1.Δ.ideal = D1'.ideal.map (ε : ci.chartRing →+* D1.M) ∧
        (∀ f : D.M, D1.π (ε (algebraMap (Localization.Away h) ci.chartRing (algebraMap D.M (Localization.Away h) f))) =
          ι (D.π f)) ∧
        D1.π (ε ci.radicalInChart) = y

def IsRootAdjoinTransform (ι : T →+* T1) (n0 : ℕ) (v : List ℚ) (w N : ℕ) (D : PointedDatum.{u, u} T) (y : T1) (D1 : PointedDatum.{u, u} T1) :
    Prop :=
  D1.n = D.n ∧ ∃ (h : D.M) (Dh : Fin D.Δ.rank → IntDerivation (Localization.Away h)),
    IsUnit (ι (D.π h)) ∧ D.Δ.CompatibleDerivations (algebraMap D.M (Localization.Away h)) Dh ∧
    (∀ P : Ideal (Localization.Away h), P.IsPrime →
      (D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh).ideal ≤ P →
      BelowClass (D.n, (D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh).invariantAt P) (n0, v)) ∧
    ∃ (F : Localization.Away h), IsUnit F ∧
    ∃ (D1o : Fin D.Δ.rank → IntDerivation (RootAdjoinedRing (w * N) F)) (ε : RootAdjoinedRing (w * N) F ≃+* D1.M) (hr : D1.Δ.rank = D.Δ.rank),
      (D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh).CompatibleDerivations
        (algebraMap (Localization.Away h) (RootAdjoinedRing (w * N) F)) D1o ∧
      (∀ i f, D1.Δ.derivation (Fin.cast hr.symm i) (ε f) = ε (D1o i f)) ∧
      D1.Δ.ideal = ((D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh).ideal.map
        (algebraMap (Localization.Away h) (RootAdjoinedRing (w * N) F))).map (ε : RootAdjoinedRing (w * N) F →+* D1.M) ∧
      (∀ f : D.M, D1.π (ε (algebraMap (Localization.Away h) (RootAdjoinedRing (w * N) F) (algebraMap D.M (Localization.Away h) f))) =
        ι (D.π f)) ∧
      D1.π (ε (adjoinedRoot (w * N) F)) = y

def IsNodeTransform (ι : T →+* T1) (n0 : ℕ) (v : List ℚ) (w N : ℕ) (D : PointedDatum.{u, u} T) (y : T1) (D1 : PointedDatum.{u, u} T1) :
    Prop :=
  IsChartTransform ι n0 v w N D y D1 ∨ IsRootAdjoinTransform ι n0 v w N D y D1

end Trans

def NodeTransformExists : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E] {T : Type u} [CommRing T] [IsLocalRing T]
    (B : Subalgebra k E) (Q : Ideal B) [Q.IsPrime], IsNormalDomE B →
    ∀ (ι : T →+* Localization.AtPrime Q), IsLocalHom ι →
    ∀ (n0 : ℕ) (v : List ℚ) (w N : ℕ), 1 ≤ w → 1 ≤ N → HasChartInputCoverOnClass.{u} v w N →
    ∀ D : PointedDatum.{u, u} T, D.IsDatumWithIdealInKer → ∀ u0 : List ℚ, InvariantLexLe u0 v → EquivInvariantPair (D.n, D.Δ.invariantAt D.pointIdeal) (n0, u0) →
    ∀ F ∈ idealOnClass n0 v D N, ι (D.π F) ≠ 0 → (∀ f ∈ idealOnClass n0 v D N, ι (D.π f) ∈ Ideal.span {ι (D.π F)}) →
    ∀ y : Localization.AtPrime Q, y ^ (w * N) = ι (D.π F) →
    ∃ D1 : PointedDatum.{u, u} (Localization.AtPrime Q), D1.IsDatumWithIdealInKer ∧ IsNodeTransform ι n0 v w N D y D1

def MoveTransformsJoin : Prop :=
  ∀ {T T1 : Type u} [CommRing T] [IsLocalRing T] [CommRing T1] [IsDomain T1] [IsLocalRing T1] (ι : T →+* T1),
    IsLocalHom ι → ∀ (n0 : ℕ) (v : List ℚ) (w N : ℕ), 1 ≤ w → 1 ≤ N →
    ∀ D D' : PointedDatum.{u, u} T, D.IsDatumWithIdealInKer → D'.IsDatumWithIdealInKer → (IsMove D D' ∨ D = D') →
    ∀ (y y' z : T1), IsUnit z → y' = z * y → y ≠ 0 →
    ∀ D1 D1' : PointedDatum.{u, u} T1, D1.IsDatumWithIdealInKer → D1'.IsDatumWithIdealInKer → IsNodeTransform ι n0 v w N D y D1 → IsNodeTransform ι n0 v w N D' y' D1' →
      MoveZigzag D1 D1'

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def PiecesJoinOverFibreProduct (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c →
    ∀ w N : ℕ, 1 ≤ w → 1 ≤ N → HasChartInputCoverOnClass.{u} v w N → e = w * N → ChartIdealIsGluedRees K sys v j N →
    ∀ (a a' : sys.ι) (c1 c1' : CS.ι) (Dn : StageDatum E (CS.admissibleCover c1) n) (Dn' : StageDatum E (CS.admissibleCover c1') n),
      sys.pair a = c1 → sys.pair a' = c1' →
    ∀ ph t ph' t' : E, IsPieceWith K sys v w N j a Dn ph t → IsPieceWith K sys v w N j a' Dn' ph' t' →
      (letI := algebraOfLe (P.base_le c1); Dn.IsStage (P.polyAction c1) (P.logIdeal c1) (P.generators c1) (CS.chart c1).val.toRingHom) →
      (letI := algebraOfLe (P.base_le c1'); Dn'.IsStage (P.polyAction c1') (P.logIdeal c1') (P.generators c1') (CS.chart c1').val.toRingHom) →
      ∀ (σ : E ≃ₐ[K] E) (P'' : Ideal (fibreProductNormalization K (stageDatumChart k Dn) (stageDatumChart k Dn') σ)), P''.IsPrime →
      ∃ (B0 : Subalgebra k E) (Q0 : Ideal B0) (hQ0 : Q0.IsPrime) (h0 : ∀ m, (RingHom.id E) ((sys.datum a).π m) ∈ B0)
        (h0' : ∀ m, (σ.toAlgHom.toRingHom) ((sys.datum a').π m) ∈ B0),
        (letI := hQ0; MoveZigzag (stageDatumPointed (sys.datum a) (RingHom.id E) B0 h0 Q0)
          (stageDatumPointed (sys.datum a') σ.toAlgHom.toRingHom B0 h0' Q0)) ∧
        ∃ (B1 : Subalgebra k E) (Q1 : Ideal B1) (hQ1 : Q1.IsPrime) (hB : B0 ≤ B1)
          (hQ : Q0 = Q1.comap (Subalgebra.inclusion hB).toRingHom) (ht : t ∈ B1),
          t ≠ 0 ∧ (∃ la ∈ B1, la ∉ idealSet Q1 ∧ σ t' = la * t) ∧
          (letI := hQ0; letI := hQ1;
            ((idealOnClass n v (stageDatumPointed (sys.datum a) (RingHom.id E) B0 h0 Q0) N).map
              (stageDatumPointed (sys.datum a) (RingHom.id E) B0 h0 Q0).π).map
              (Localization.localRingHom Q0 Q1 (Subalgebra.inclusion hB).toRingHom hQ) =
            Ideal.span {algebraMap B1 (Localization.AtPrime Q1) ⟨t, ht⟩ ^ (w * N)}) ∧
          ∀ U : Finset B1, (∀ u ∈ U, u ∉ Q1) →
            ∃ (B2 : Subalgebra k E) (Q2 : Ideal B2) (hQ2 : Q2.IsPrime) (hB2 : B1 ≤ B2),
              Q1 = Q2.comap (Subalgebra.inclusion hB2).toRingHom ∧ IsNormalDomE B2 ∧
              fibreProductNormalization K (stageDatumChart k Dn) (stageDatumChart k Dn') σ ≤ B2 ∧
              idealSet Q2 ∩ (fibreProductNormalization K (stageDatumChart k Dn) (stageDatumChart k Dn') σ : Set E) = idealSet P'' ∧
              IsEtaleOverAt (stageDatumChart k Dn) B2 (idealSet Q2) ∧ IsEtaleOverAt (autImage K σ (stageDatumChart k Dn')) B2 (idealSet Q2) ∧
              ∀ u ∈ U, ∃ r ∈ B2, r ^ (w * N) = (u : E)

end Foliation.AllRanks.Global.Stages

end
