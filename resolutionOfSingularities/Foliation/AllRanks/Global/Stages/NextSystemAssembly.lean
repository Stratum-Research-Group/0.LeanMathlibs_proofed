import Foliation.AllRanks.Global.Stages.OneStepAssembly

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Clauses

variable (K : IntermediateField k E) {CS : ChartSystem k E K} {ρ n : ℕ}

def MembersAreStages (P : PresentationSystem K CS ρ n) (S : StageSystem K CS n) : Prop :=
  ∀ a, letI := algebraOfLe (P.base_le (S.pair a));
    (S.datum a).IsStage (P.polyAction (S.pair a)) (P.logIdeal (S.pair a)) (P.generators (S.pair a)) (CS.chart (S.pair a)).val.toRingHom

def ChartPrimesLieOver (Y1 : Model k K) (S : StageSystem K CS n) : Prop :=
  ∀ a (Q : Ideal (S.chart K a)), Q.IsPrime → ∃ R ∈ Y1, LiesOverPoint K (S.chart K a) Q R

def PointsUnderChartPrimes (Y1 : Model k K) (S : StageSystem K CS n) : Prop :=
  ∀ R ∈ Y1, ∃ a, ∃ Q : Ideal (S.chart K a), Q.IsPrime ∧ LiesOverPoint K (S.chart K a) Q R

def EtaleOverCoarseOffZ (X : Model k K) (π : IdealSheaf k K) (Y1 : Model k K) (S : StageSystem K CS n) : Prop :=
  ∀ a (Q : Ideal (S.chart K a)), Q.IsPrime → PrimeOffZ K X π (S.chart K a) Q →
    EtaleOverCoarseAt K Y1 (S.chart K a) (idealSet Q)

def PrimesOverPointPaired (Y1 : Model k K) (S : StageSystem K CS n) : Prop :=
  ∀ a a' (Q : Ideal (S.chart K a)) (Q' : Ideal (S.chart K a')), Q.IsPrime → Q'.IsPrime → ∀ R ∈ Y1,
    LiesOverPoint K (S.chart K a) Q R → LiesOverPoint K (S.chart K a') Q' R →
    ∃ σ : E ≃ₐ[K] E, ∃ P'' : Ideal (fibreProductNormalization K (S.chart K a) (S.chart K a') σ), P''.IsPrime ∧
      idealSet P'' ∩ (S.chart K a : Set E) = idealSet Q ∧
      idealSet P'' ∩ (autImage K σ (S.chart K a') : Set E) = σ '' idealSet Q'

def FibreProductEtale (S : StageSystem K CS n) : Prop :=
  ∀ a a' (σ : E ≃ₐ[K] E) (P'' : Ideal (fibreProductNormalization K (S.chart K a) (S.chart K a') σ)), P''.IsPrime →
    IsEtaleOverAt (S.chart K a) (fibreProductNormalization K (S.chart K a) (S.chart K a') σ) (idealSet P'') ∧
    IsEtaleOverAt (autImage K σ (S.chart K a')) (fibreProductNormalization K (S.chart K a) (S.chart K a') σ) (idealSet P'')

def FibreProductEtaleRefinements (S : StageSystem K CS n) : Prop :=
  ∀ a a' (σ : E ≃ₐ[K] E) (P'' : Ideal (fibreProductNormalization K (S.chart K a) (S.chart K a') σ)), P''.IsPrime →
    ∃ B'' : Subalgebra k E, ∃ Q'' : Ideal B'', ∃ hQ : Q''.IsPrime,
      fibreProductNormalization K (S.chart K a) (S.chart K a') σ ≤ B'' ∧ IsNormalDomE B'' ∧
      idealSet Q'' ∩ (fibreProductNormalization K (S.chart K a) (S.chart K a') σ : Set E) = idealSet P'' ∧
      IsEtaleOverAt (S.chart K a) B'' (idealSet Q'') ∧ IsEtaleOverAt (autImage K σ (S.chart K a')) B'' (idealSet Q'') ∧
      ∃ (h : ∀ m, (RingHom.id E) ((S.datum a).π m) ∈ B'')
        (h' : ∀ m, (σ.toAlgHom.toRingHom) ((S.datum a').π m) ∈ B''),
        letI := hQ; MoveZigzag (S.pointedDatum K a (RingHom.id E) B'' h Q'') (S.pointedDatum K a' σ.toAlgHom.toRingHom B'' h' Q'')

def LocalRingsFromIntegralClosure (Y1 : Model k K) (S : StageSystem K CS n) : Prop :=
  ∀ a (Q : Ideal (S.chart K a)), Q.IsPrime → ∀ R ∈ Y1, LiesOverPoint K (S.chart K a) Q R →
    ∃ M : Ideal (integralClosureIn K R (IntermediateField.adjoin k (S.chart K a : Set E))), M.IsMaximal ∧
      locE (S.chart K a) Q = locE (integralClosureIn K R (IntermediateField.adjoin k (S.chart K a : Set E))) M

def OffZPrimesFinished (X : Model k K) (π : IdealSheaf k K) (S : StageSystem K CS n) : Prop :=
  ∀ a (Q : Ideal (S.chart K a)), Q.IsPrime → PrimeOffZ K X π (S.chart K a) Q →
    ∀ q : Ideal (S.datum a).M, (∀ m, m ∈ q ↔ (S.datum a).π m ∈ idealSet Q) → IsFinishedValue n ((S.datum a).Δ.invariantAt q)

def EtalePointsFinished (P : PresentationSystem K CS ρ n) (S : StageSystem K CS n) : Prop :=
  ∀ a (q : Ideal (S.datum a).M), q.IsPrime → RingHom.ker (S.datum a).π ≤ q →
    (∃ Q0 : Ideal (CS.chart (S.pair a)), Q0.IsPrime ∧ IsEtaleOverAt (CS.admissibleCover (S.pair a)) (CS.chart (S.pair a)) (idealSet Q0) ∧
      letI := algebraOfLe (P.base_le (S.pair a));
      ∀ f : MvPolynomial (Fin n) (CS.admissibleCover (S.pair a)),
        (S.datum a).σ0 f ∈ q ↔ ((MvPolynomial.aeval (P.generators (S.pair a)) f : CS.chart (S.pair a)) : E) ∈ idealSet Q0) →
    IsFinishedValue n ((S.datum a).Δ.invariantAt q)

def LogDerivationsLiftToDatum (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (S : StageSystem K CS n) : Prop :=
  ∀ a, ∀ θ ∈ foliationLogTangent K F X π (CS.chart (S.pair a)), ∃ Th : Fin (S.datum a).Δ.rank → (S.datum a).M,
    (∀ m, (S.datum a).π ((S.datum a).Δ.action Th m) = θ ((S.datum a).π m)) ∧
    ∀ f ∈ (S.datum a).Δ.ideal, (S.datum a).Δ.action Th f ∈ (S.datum a).Δ.ideal

def ValuativeDerivationsGenerated (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (S : StageSystem K CS n) : Prop :=
  ∀ a (K' : IntermediateField k E) (s : Finset E), (∀ x ∈ s, IsAlgebraic (InvariantIdeals.fractionFieldIn (S.chart K a)) x) →
    K' = IntermediateField.adjoin k ((InvariantIdeals.fractionFieldIn (S.chart K a) : Set E) ∪ (s : Set E)) →
    ∀ μ : AddValuation K' (WithTop ℤ),
      InvariantIdeals.IsDivisorialCenteredOver K' (S.chart K a) (idealOnChart K X π (S.chart K a)) μ →
      ∀ θ ∈ InvariantIdeals.foliationValuationLattice K F K' μ, ∃ (L : ℕ) (Y : Fin L → Fin (S.datum a).Δ.rank → (S.datum a).M) (c : Fin L → E),
        (∀ l, c l ∈ InvariantIdeals.valuationRingIn K' μ) ∧
        ∀ m, θ ((S.datum a).π m) = ∑ l, c l * (S.datum a).π ((S.datum a).Δ.action (Y l) m)

theorem isStageSystem_of_clauses (P : PresentationSystem K CS ρ n) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (Y1 : Model k K) (S : StageSystem K CS n)
    (hA : MembersAreStages K P S) (hB1 : ChartPrimesLieOver K Y1 S) (hB2 : PointsUnderChartPrimes K Y1 S) (hC : EtaleOverCoarseOffZ K X π Y1 S) (hD : PrimesOverPointPaired K Y1 S)
    (hE1 : FibreProductEtale K S) (hE2 : FibreProductEtaleRefinements K S) (hZ : LocalRingsFromIntegralClosure K Y1 S) (hFZ : OffZPrimesFinished K X π S) (hFin : EtalePointsFinished K P S)
    (hPin : LogDerivationsLiftToDatum K F X π S) (hPg2 : ValuativeDerivationsGenerated K F X π S) :
    S.IsStageSystem K P F X π Y1 :=
  ⟨hA, ⟨hB1, hB2⟩, hC, hD,
    fun a a' σ P'' hP => ⟨(hE1 a a' σ P'' hP).1, (hE1 a a' σ P'' hP).2, hE2 a a' σ P'' hP⟩, hZ, hFZ, hFin,
    hPin, hPg2⟩

def NextChartsAreRootCharts (sys sys' : StageSystem K CS n) (j : Subalgebra k E → Set E) (e : ℕ) : Prop :=
  ∀ a', ∃ a, ∃ g ∈ sys.chart K a, g ≠ 0 ∧ IsEtaleChart K (sys.charts K) (awayE (sys.chart K a) g) ∧
    IsSystemChart K (sys.charts K) (awayE (sys.chart K a) g) ∧
    ∃ ph ∈ j (awayE (sys.chart K a) g), ph ≠ 0 ∧ ∃ s : E, s ^ e = ph ∧
      sys'.chart K a' = rootChart (awayE (sys.chart K a) g) (j (awayE (sys.chart K a) g)) ph s

end Clauses

def StepHypotheses (Good : CoverGoodness k E) (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K)
    (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K) : Prop :=
  IsAlgClosed k ∧ CharZero k ∧ IsAlgClosed E ∧ Algebra.IsAlgebraic K E ∧ IsCoveredPair K Good F X π V Y CS ∧
  P.IsPresentation K F X π ∧ sys.IsStageSystem K P F X π Yi ∧ (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) ∧
  sys.IsMaxValue K v ∧ ¬ IsFinishedValue n v ∧ StepIdealClauses K sys v j e ∧ ZeroLocusLiesOverZ K X π sys j ∧ CoarseIdealClauses K Yi sys j N' c ∧
  (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace (normalizedBlowup Yi c) W)

def ConstructedNextSystem (K : IntermediateField k E) {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    (X : Model k K) (π : IdealSheaf k K) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e : ℕ) (c : IdealSheaf k K)
    (sys' : StageSystem K CS n) : Prop :=
  NextChartsAreRootCharts K sys sys' j e ∧ MembersAreStages K P sys' ∧ PointsUnderChartPrimes K (normalizedBlowup Yi c) sys' ∧ FibreProductEtaleRefinements K sys' ∧ OffZPrimesFinished K X π sys' ∧ EtalePointsFinished K P sys' ∧
    sys'.AllValuesLt K v

def NextSystemConstructible (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c → ∃ sys' : StageSystem K CS n, ConstructedNextSystem K P X π Yi sys v j e c sys' ∧
      LogDerivationsLiftToDatum K F X π sys' ∧ ValuativeDerivationsGenerated K F X π sys'

def RootChartsAreEtaleCharts (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c → ∀ sys' : StageSystem K CS n, ConstructedNextSystem K P X π Yi sys v j e c sys' →
    ∀ B, IsEtaleChart K (sys.charts K) B → IsSystemChart K (sys.charts K) B → ∀ ph ∈ j B, ph ≠ 0 → ∀ s : E, s ^ e = ph →
      IsEtaleChart K (sys'.charts K) (rootChart B (j B) ph s)

def NextChartPrimesLieOver (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c → ∀ sys' : StageSystem K CS n, ConstructedNextSystem K P X π Yi sys v j e c sys' →
    ChartPrimesLieOver K (normalizedBlowup Yi c) sys'

def NextChartsEtaleOffZ (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c → ∀ sys' : StageSystem K CS n, ConstructedNextSystem K P X π Yi sys v j e c sys' →
    EtaleOverCoarseOffZ K X π (normalizedBlowup Yi c) sys'

def NextPrimesOverPointPaired (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c → ∀ sys' : StageSystem K CS n, ConstructedNextSystem K P X π Yi sys v j e c sys' →
    PrimesOverPointPaired K (normalizedBlowup Yi c) sys'

def NextFibreProductEtale (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c → ∀ sys' : StageSystem K CS n, ConstructedNextSystem K P X π Yi sys v j e c sys' →
    FibreProductEtale K sys'

def NextLocalRingsFromIntegralClosure (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c → ∀ sys' : StageSystem K CS n, ConstructedNextSystem K P X π Yi sys v j e c sys' →
    LocalRingsFromIntegralClosure K (normalizedBlowup Yi c) sys'

theorem nextStageSystemExists_of_clauses (Good : CoverGoodness k E) (hB : NextSystemConstructible Good) (hR : RootChartsAreEtaleCharts Good)
    (hB1 : NextChartPrimesLieOver Good) (hC : NextChartsEtaleOffZ Good) (hD : NextPrimesOverPointPaired Good) (hE1 : NextFibreProductEtale Good)
    (hZ : NextLocalRingsFromIntegralClosure Good) : NextStageSystemExists Good := by
  intro hk h0 hE K hKE F X π V Y CS hCP ρ n P hP Yi sys hsys hW v hmax hfin j e hj hjZ N' c hc hM
  have hctx : StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c :=
    ⟨hk, h0, hE, hKE, hCP, hP, hsys, hW, hmax, hfin, hj, hjZ, hc, hM⟩
  obtain ⟨sys', hbuilt, hPin', hPg2'⟩ := hB K F X π V Y CS P Yi sys v j e N' c hctx
  obtain ⟨hshape, hA, hB2, hE2, hFZ, hFin, hL⟩ := id hbuilt
  have he : 0 < e := by
    obtain ⟨w, N, hw, hN, -, he, -⟩ := hj.2
    rw [he]
    exact Nat.mul_pos hw hN
  refine ⟨sys', ⟨he, ?_, hR K F X π V Y CS P Yi sys v j e N' c hctx sys' hbuilt⟩, ?_, hL⟩
  · intro a'
    obtain ⟨a, g, -, -, hEt, hSy, ph, hph, hph0, s, hs, heq⟩ := hshape a'
    exact ⟨_, hEt, hSy, ph, hph, hph0, s, hs, heq⟩
  · exact isStageSystem_of_clauses K P F X π (normalizedBlowup Yi c) sys' hA (hB1 K F X π V Y CS P Yi sys v j e N' c hctx sys' hbuilt) hB2
      (hC K F X π V Y CS P Yi sys v j e N' c hctx sys' hbuilt) (hD K F X π V Y CS P Yi sys v j e N' c hctx sys' hbuilt)
      (hE1 K F X π V Y CS P Yi sys v j e N' c hctx sys' hbuilt) hE2 (hZ K F X π V Y CS P Yi sys v j e N' c hctx sys' hbuilt)
      hFZ hFin hPin' hPg2'

theorem stageStepExists_of_construction (Good : CoverGoodness k E) (hJ : StepIdealExists Good) (hC : CoarseIdealExists Good) (hM : NormalizedBlowupOpenInModel.{u})
    (hB : NextSystemConstructible Good) (hR : RootChartsAreEtaleCharts Good) (hB1 : NextChartPrimesLieOver Good) (hCZ : NextChartsEtaleOffZ Good)
    (hD : NextPrimesOverPointPaired Good) (hE1 : NextFibreProductEtale Good) (hZ : NextLocalRingsFromIntegralClosure Good) : StageStepExists Good :=
  stageStepExists_of_clauses Good hJ hC hM (nextStageSystemExists_of_clauses Good hB hR hB1 hCZ hD hE1 hZ)

end Foliation.AllRanks.Global.Stages

end
