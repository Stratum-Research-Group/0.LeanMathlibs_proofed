import Foliation.AllRanks.Global.LocalGoodness.ListedPieceStatements
import Foliation.AllRanks.Global.Stages.ResolutionInCharts
import Foliation.AllRanks.Global.JoinOfModels.GluingTwoListedPieces

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def goodAdmissibleCoverFn : Stages.CoverGoodness k E := fun K F X π C => InvariantIdeals.IsFoliationGood K F C (Stages.idealOnChart K X π C)

def IsClosedPointIn {K : IntermediateField k E} (V : Model k K) (x : Subalgebra k K) : Prop :=
  x ∈ V ∧ ∀ R ∈ V, R ≤ x → R = x

def IsLocalEquationsAt {K : IntermediateField k E} (La : DivisorList k K) (x : Subalgebra k K) (h : Fin La.length → K) : Prop :=
  ∀ a, h a ≠ 0 ∧ La.divisor a x = spanIn x {h a}

def IsPreGoodPiece (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (ff : FrameData K F X π) (Sg : Model k K) : Prop :=
  ff.IsFrameOpen Sg ∧ InvariantIdeals.IsPreGood K F (pullback X π) Sg

def listOnBlowup {K : IntermediateField k E} (V : Model k K) (La Mb : DivisorList k K) : DivisorList k K :=
  DivisorList.concat (La.pullback V) Mb

def invertibleLocus {K : IntermediateField k E} (V : Model k K) (af : IdealSheaf k K) (Mb : DivisorList k K) : Model k K :=
  {R | R ∈ V ∧ (∃ g : K, g ≠ 0 ∧ af R = spanIn R {g}) ∧
    ∀ R' ∈ normalizedBlowup V af, Dominates R' R → ∀ c, IsDivisorZeroAt (Mb.divisor c) R'}

def trivialLocus {K : IntermediateField k E} (V : Model k K) (af : IdealSheaf k K) (Mb : DivisorList k K) : Model k K :=
  {R | R ∈ invertibleLocus V af Mb ∧ (1 : K) ∈ af R}

def exceptionalList {K : IntermediateField k E} (S : Stages.ResolutionSequence k E K) : DivisorList k K :=
  ⟨S.length, fun i => pullback (S.coarseSpace i.val) (S.coarseIdeal i.val), fun i => S.rootOrder i.val * S.integralClosureExponent i.val⟩

def resolvedList {K : IntermediateField k E} (V : Model k K) (La Mb : DivisorList k K) (af : IdealSheaf k K)
    (S : Stages.ResolutionSequence k E K) : DivisorList k K :=
  DivisorList.concat ((listOnBlowup V La Mb).pullback (normalizedBlowup V af)) (exceptionalList S)

def resolvedListOfCoveredPair {K : IntermediateField k E} (Yq : Model k K) (Laq : DivisorList k K) (S : Stages.ResolutionSequence k E K) :
    DivisorList k K :=
  DivisorList.concat (Laq.pullback Yq) (exceptionalList S)

theorem resolvedList_eq_resolvedListOfCoveredPair {K : IntermediateField k E} (V : Model k K) (La Mb : DivisorList k K) (af : IdealSheaf k K)
    (S : Stages.ResolutionSequence k E K) : resolvedList V La Mb af S = resolvedListOfCoveredPair (normalizedBlowup V af) (listOnBlowup V La Mb) S := rfl

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def IsKummerChartSystem (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K) (Mb : DivisorList k K)
    (CS : Stages.ChartSystem k E K) : Prop :=
  ∀ c, ∃ (A : Subalgebra k K) (h : Fin La.length → K) (A' : Subalgebra k K) (m : Fin Mb.length → K),
    IsTrivializedAffine V La A h ∧ InvariantIdeals.IsFoliationGood K F (frameKummerChart ff A La h) (piGens K X π A) ∧
    IsAffineChart A' ∧ spec A' ⊆ normalizedBlowup V af ∧ A ≤ A' ∧ (∀ c', m c' ≠ 0 ∧ ∀ R ∈ spec A', Mb.divisor c' R = spanIn R {m c'}) ∧
    CS.base c = A ∧ CS.admissibleCover c = frameKummerChart ff A La h ∧
    CS.chart c = frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m)

def IsKummerChartsOf (ff : FrameData K F X π) (Yq : Model k K) (Laq : DivisorList k K) (CS : Stages.ChartSystem k E K) :
    Prop :=
  ∀ c, ∃ (A' : Subalgebra k K) (h' : Fin Laq.length → K), IsTrivializedAffine Yq Laq A' h' ∧ CS.chart c = frameKummerChart ff A' Laq h'

def IsResolutionOutput (Y : Model k K) (CS : Stages.ChartSystem k E K) (S : Stages.ResolutionSequence k E K) : Prop :=
  S.coarseSpace 0 = Y ∧ S.charts 0 = CS.toChartFamily ∧
    (∀ i < S.length, Stages.IsRootStep K (S.charts i) (S.charts (i + 1)) (S.center i) (S.rootOrder i)) ∧
    Stages.LastStageGoodPointCharts K goodAdmissibleCoverFn F X π S ∧ Stages.StagesAreNormalizedBlowups K X π S ∧ Stages.CenterOverNonEtaleLocus K X π CS S ∧
    Stages.StepIsoWhereCenterUnit K S ∧ Stages.LogTangentPreservesStages K F X π S ∧ Stages.StagesQuasiFiniteSeparated K S

theorem exists_resolutionOutput (hRES : Stages.RootStackResolutionInCharts k E goodAdmissibleCoverFn) (hk : IsAlgClosed k) (h0 : CharZero k)
    (hE : IsAlgClosed E) (halg : Algebra.IsAlgebraic K E) (V Y : Model k K) (CS : Stages.ChartSystem k E K)
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Y CS) : ∃ S, IsResolutionOutput K F X π Y CS S := by
  obtain ⟨S, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hRES hk h0 hE K halg F X π V Y CS hCP
  exact ⟨S, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

def KummerChartGoodOfHenselianCover : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Sg : Model k K) (La : DivisorList k K), IsFrameList ff Sg La →
    ∀ x : Subalgebra k K, IsClosedPointIn Sg x → ∀ h : Fin La.length → K, IsLocalEquationsAt La x h →
    (∃ N : InvariantIdeals.EtaleNeighborhood K Sg, N.LiesOver x ∧ ∃ Bx : Subalgebra k E,
        InvariantIdeals.IsGoodAdmissibleCover K F N.etaleRing Bx (piGens K X π N.piece) ∧
        InvariantIdeals.fractionFieldIn Bx ≤ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ frameKummerField ff La h) →
    ∃ A : Subalgebra k K, IsTrivializedAffine Sg La A h ∧ x ∈ spec A ∧
      InvariantIdeals.IsFoliationGood K F (frameKummerChart ff A La h) (piGens K X π A)

def IsRootDivisorEquationAt (S : Stages.ResolutionSequence k E K) (i : ℕ) (B'' : Subalgebra k E) (Q'' : Ideal B'') (s : E) : Prop :=
  ∃ Bi C : Subalgebra k E, Stages.IsEtaleChart K (S.charts i) Bi ∧ Stages.IsSystemChart K (S.charts i) Bi ∧
    Stages.IsEtaleChart K (S.charts (i + 1)) C ∧ Bi ≤ C ∧
    C ≤ B'' ∧ s ∈ C ∧ ∀ P : Ideal C, P.IsPrime → Stages.idealSet P = Stages.idealSet Q'' ∩ (C : Set E) →
      spanIn (Stages.locE C P) (S.center i Bi) = spanIn (Stages.locE C P) {s ^ S.rootOrder i}

def ChartFieldKummerForm : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V Yq : Model k K) (Laq : DivisorList k K)
    (CS : Stages.ChartSystem k E K), IsFrameList ff Yq Laq → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Yq CS →
    IsKummerChartsOf K F X π ff Yq Laq CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π Yq CS S →
    ∀ x : Subalgebra k K, IsClosedPointIn (S.coarseSpace S.length) x →
    ∀ B : Subalgebra k E, Stages.IsEtaleChart K (S.charts S.length) B → ∀ Q : Ideal B, Q.IsPrime → Stages.LiesOverPoint K B Q x →
    ∀ hh : Fin (resolvedListOfCoveredPair Yq Laq S).length → K, IsLocalEquationsAt (resolvedListOfCoveredPair Yq Laq S) x hh →
      ∃ N : InvariantIdeals.EtaleNeighborhood K (S.coarseSpace S.length), N.LiesOver x ∧
      ∃ B'' : Subalgebra k E, ∃ Q'' : Ideal B'', Q''.IsPrime ∧ B ≤ B'' ∧ N.etaleRing ≤ B'' ∧
        Stages.idealSet Q'' ∩ (B : Set E) = Stages.idealSet Q ∧ Stages.IsEtaleOverAt B B'' (Stages.idealSet Q'') ∧
        (∀ b : K, b ∈ N.piece → ((b : E) ∈ Stages.idealSet Q'' ↔ b ∈ nonUnits x)) ∧
        InvariantIdeals.fractionFieldIn B ≤ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ frameKummerField ff (resolvedListOfCoveredPair Yq Laq S) hh

def ListedBlowupData (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K) (Mb : DivisorList k K) : Prop :=
  IsListedPiece ff V La ∧ IsCoherentIdeal V af ∧ IsCosupportedIn V af (pullback ff.model ff.β) ∧
    IsFrameList ff (normalizedBlowup V af) Mb ∧ Mb.IsEffective (normalizedBlowup V af)

def BlowupIsCoveredPair (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K) (Mb : DivisorList k K) : Prop :=
  ff.IsFrameOpen (normalizedBlowup V af) ∧
    (∀ R : Subalgebra k K, (R ∈ normalizedBlowup V af ∧ ¬ ff.IsOverResidualLocus R) ↔ (R ∈ V ∧ ¬ ff.IsOverResidualLocus R)) ∧
    IsFrameList ff (normalizedBlowup V af) (listOnBlowup V La Mb) ∧
    ∃ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS ∧
      Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS ∧
      ∀ R ∈ Stages.nonEtaleLocus K CS (normalizedBlowup V af), ∀ R₀ ∈ V, Dominates R R₀ → R₀ ∉ invertibleLocus V af Mb ∧ ff.IsOverResidualLocus R₀

def ResolutionIsNormalizedBlowup (ff : FrameData K F X π) (V : Model k K) (af : IdealSheaf k K) (Mb : DivisorList k K) (S : Stages.ResolutionSequence k E K) :
    Prop :=
  IsPreGoodPiece K F X π ff (S.coarseSpace S.length) ∧
    (∃ a : IdealSheaf k K, IsCoherentIdeal V a ∧ IsCosupportedIn V a (pullback ff.model ff.β) ∧
      (∀ R ∈ invertibleLocus V af Mb, ∃ g : K, g ≠ 0 ∧ a R = spanIn R {g}) ∧ (∀ R ∈ trivialLocus V af Mb, (1 : K) ∈ a R) ∧
      S.coarseSpace S.length = normalizedBlowup V a) ∧
    tube ff.model ff.β (S.coarseSpace S.length) = tube ff.model ff.β V ∧
    (∀ R ∈ invertibleLocus V af Mb, R ∈ S.coarseSpace S.length ∧ ∀ R' ∈ S.coarseSpace S.length, Dominates R' R → R' = R) ∧
    ∀ R ∈ S.coarseSpace S.length, ∃ g : K, g ≠ 0 ∧ pullback V af R = spanIn R {g}

def ResolvedListIsListedPiece (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K) (Mb : DivisorList k K)
    (S : Stages.ResolutionSequence k E K) : Prop :=
  (∀ i < S.length, IsCartierOn (S.coarseSpace (i + 1)) (pullback (S.coarseSpace i) (S.coarseIdeal i)) ∧
    (∀ R ∈ S.coarseSpace (i + 1), pullback (S.coarseSpace i) (S.coarseIdeal i) R ⊆ (R : Set K)) ∧
    (∀ R ∈ S.coarseSpace (i + 1), ¬ ff.IsOverResidualLocus R → IsDivisorZeroAt (pullback (S.coarseSpace i) (S.coarseIdeal i)) R) ∧
    ∀ R ∈ S.coarseSpace (i + 1), (∃ R₀ ∈ invertibleLocus V af Mb, Dominates R R₀) → IsDivisorZeroAt (pullback (S.coarseSpace i) (S.coarseIdeal i)) R) ∧
  IsListedPiece ff (S.coarseSpace S.length) (resolvedList V La Mb af S) ∧
  (La.IsEffective V → (resolvedList V La Mb af S).IsEffective (S.coarseSpace S.length))

def KummerChartDerivationsPreserveTower (CS : Stages.ChartSystem k E K) (S : Stages.ResolutionSequence k E K) : Prop :=
  ∀ c, Stages.IsEtaleChart K (S.charts 0) (CS.chart c) ∧
    ∀ θ ∈ Stages.foliationLogTangent K F X π (CS.chart c), ∀ i ≤ S.length, ∀ Bi, Stages.IsEtaleChart K (S.charts i) Bi → CS.chart c ≤ Bi →
      (∀ b ∈ Bi, θ b ∈ Bi) ∧ (∀ f ∈ Stages.idealOnChart K X π Bi, θ f ∈ Stages.idealOnChart K X π Bi) ∧
      (i < S.length → Stages.IsSystemChart K (S.charts i) Bi → ∀ f ∈ S.center i Bi, θ f ∈ S.center i Bi)

def ResolutionIdealInvariant (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K) (Mb : DivisorList k K)
    (S : Stages.ResolutionSequence k E K) : Prop :=
  (∃ i : IdealSheaf k K, IsCoherentIdeal (normalizedBlowup V af) i ∧ IsCosupportedIn (normalizedBlowup V af) i (pullback ff.model ff.β) ∧
    (∀ R ∈ normalizedBlowup V af, (∃ R₀ ∈ invertibleLocus V af Mb, Dominates R R₀) → (1 : K) ∈ i R) ∧
    S.coarseSpace S.length = normalizedBlowup (normalizedBlowup V af) i) ∧
  ∀ i : IdealSheaf k K, IsCoherentIdeal (normalizedBlowup V af) i → IsCosupportedIn (normalizedBlowup V af) i (pullback ff.model ff.β) → S.coarseSpace S.length = normalizedBlowup (normalizedBlowup V af) i →
    ∀ U : Model k K, IsOpenSubspace U (normalizedBlowup V af) → IsListedPiece ff U (listOnBlowup V La Mb) →
      InvariantIdeals.IsInvariantIdeal K F (pullback X π) U i

def CosuppInZOfCosuppOverBoundary : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (U : Model k K) (i : IdealSheaf k K), ff.IsFrameOpen U →
    IsCoherentIdeal U i → IsCosupportedIn U i (pullback ff.model ff.β) → IsCosupportedIn U i (pullback X π)

def ResolutionForLists : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
    (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb →
    BlowupIsCoveredPair K F X π ff V La af Mb ∧
    ∀ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS →
      Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π (normalizedBlowup V af) CS S →
      ResolutionIsNormalizedBlowup K F X π ff V af Mb S ∧ ResolvedListIsListedPiece K F X π ff V La af Mb S ∧ KummerChartDerivationsPreserveTower K F X π CS S ∧
        ResolutionIdealInvariant K F X π ff V La af Mb S

def ResolutionForListsInvariance : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
    (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb →
    ∀ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS →
      Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π (normalizedBlowup V af) CS S → ResolutionIdealInvariant K F X π ff V La af Mb S

theorem resolutionForListsInvariance_of_resolutionForLists (h : ResolutionForLists K F X π) : ResolutionForListsInvariance K F X π := by
  intro h0 ff V La af Mb hD CS hK hCP S hS
  exact ((h h0 ff V La af Mb hD).2 CS hK hCP S hS).2.2.2

def IsResolutionAlongIdeal (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (aa : IdealSheaf k K) (Y' : Model k K)
    (La' : DivisorList k K) : Prop :=
  ∃ (CS : Stages.ChartSystem k E K) (S : Stages.ResolutionSequence k E K),
    IsKummerChartSystem K F X π ff V La aa DivisorList.empty CS ∧
    Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V aa) CS ∧ IsResolutionOutput K F X π (normalizedBlowup V aa) CS S ∧
    Y' = S.coarseSpace S.length ∧ La' = resolvedList V La DivisorList.empty aa S

theorem exists_resolutionAlongIdeal (hRES : Stages.RootStackResolutionInCharts k E goodAdmissibleCoverFn) (hk : IsAlgClosed k) (h0 : CharZero k)
    (hE : IsAlgClosed E) (halg : Algebra.IsAlgebraic K E) (ff : FrameData K F X π) (V : Model k K)
    (La : DivisorList k K) (aa : IdealSheaf k K) (CS : Stages.ChartSystem k E K)
    (hK : IsKummerChartSystem K F X π ff V La aa DivisorList.empty CS)
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V aa) CS) :
    ∃ Y' La', IsResolutionAlongIdeal K F X π ff V La aa Y' La' := by
  obtain ⟨S, hS⟩ := exists_resolutionOutput K F X π hRES hk h0 hE halg V (normalizedBlowup V aa) CS hCP
  exact ⟨S.coarseSpace S.length, resolvedList V La DivisorList.empty aa S, CS, S, hK, hCP, hS, rfl, rfl⟩

def ResolutionAlongIdealIsPiece : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (aa : IdealSheaf k K),
    IsListedPiece ff V La → IsCoherentIdeal V aa → IsCosupportedIn V aa (pullback ff.model ff.β) →
    (∃ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La aa DivisorList.empty CS ∧
      Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V aa) CS ∧
      ∀ R ∈ Stages.nonEtaleLocus K CS (normalizedBlowup V aa), ∀ R₀ ∈ V, Dominates R R₀ → (1 : K) ∉ aa R₀ ∧ ff.IsOverResidualLocus R₀) ∧
    ∀ Y' La', IsResolutionAlongIdeal K F X π ff V La aa Y' La' →
      IsPreGoodPiece K F X π ff Y' ∧
      (∃ a : IdealSheaf k K, IsCoherentIdeal V a ∧ IsCosupportedIn V a (pullback ff.model ff.β) ∧ Y' = normalizedBlowup V a) ∧
      tube ff.model ff.β Y' = tube ff.model ff.β V ∧
      (∀ R ∈ Y', ∃ g : K, g ≠ 0 ∧ pullback V aa R = spanIn R {g}) ∧
      (∀ R ∈ V, (∃ g : K, g ≠ 0 ∧ aa R = spanIn R {g}) → R ∈ Y' ∧ ∀ R' ∈ Y', Dominates R' R → R' = R) ∧
      IsListedPiece ff Y' La' ∧ (La.IsEffective V → La'.IsEffective Y') ∧
      ∀ b : Fin La'.length, La.length ≤ b.val → ∀ R ∈ Y',
        (∃ R₀ ∈ V, (∃ g : K, g ≠ 0 ∧ aa R₀ = spanIn R₀ {g}) ∧ Dominates R R₀) → IsDivisorZeroAt (La'.divisor b) R

def ListedStructureSeesIdeals : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Kc : Set (AnalyticFrameLocus ff.model ff.β)) (W' V : Model k K) (La : DivisorList k K),
    IsListedStructure ff Kc W' V La → ∀ (t : ℕ) (J : Fin t → IdealSheaf k K),
    (∀ l, IsCoherentIdeal ff.model (J l) ∧ IsCosupportedIn ff.model (J l) ff.β) → (∃ l, J l = ff.β) →
    ∀ Y' La', IsResolutionAlongIdeal K F X π ff V La (pullback ff.model (JoinOfModels.idealListProd (List.ofFn J))) Y' La' →
      ∃ W'' : Model k K, IsFrameBlowupModel ff.model ff.β W'' ∧ IsOpenSubspace Y' W'' ∧ IsListedStructure ff Kc W'' Y' La' ∧
        tube ff.model ff.β Y' = tube ff.model ff.β V ∧ (∀ R' ∈ Y', ∃ R ∈ V, Dominates R' R) ∧
        (∀ l, ∀ R ∈ Y', ∃ g : K, g ≠ 0 ∧ pullback ff.model (J l) R = spanIn R {g}) ∧
        ∃ Lae : DivisorList k K, Lae.IsEffective Y' ∧ (∀ y ∈ Y', ListDominatesAt Y' La' Lae y) ∧
          IsListedStructure ff Kc W'' Y' Lae

end Foliation.AllRanks.Global.FieldCriterion
