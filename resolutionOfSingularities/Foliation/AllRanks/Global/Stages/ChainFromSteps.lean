import Foliation.AllRanks.Global.Stages.ChainChartFamilies
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages

universe u

section Chain

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem isIdealSheaf_congr_of_same_charts {CS CS' : ChartFamily k E} (hEt : ∀ B, IsEtaleChart K CS B ↔ IsEtaleChart K CS' B)
    (hSy : ∀ B, IsSystemChart K CS B ↔ IsSystemChart K CS' B)
    (j : Subalgebra k E → Set E) : IsIdealSheaf K CS j ↔ IsIdealSheaf K CS' j := by
  unfold IsIdealSheaf
  simp only [hEt, hSy]

theorem isRootStep_congr_of_same_charts {CS CS' : ChartFamily k E} (hEt : ∀ B, IsEtaleChart K CS B ↔ IsEtaleChart K CS' B)
    (hSy : ∀ B, IsSystemChart K CS B ↔ IsSystemChart K CS' B)
    (CS'' : ChartFamily k E) (j : Subalgebra k E → Set E) (e : ℕ) :
    IsRootStep K CS CS'' j e ↔ IsRootStep K CS' CS'' j e := by
  unfold IsRootStep
  simp only [hEt, hSy]

def natSeqCons {α : Type*} (a : α) (f : ℕ → α) : ℕ → α
  | 0 => a
  | i + 1 => f i

@[simp] theorem natSeqCons_zero {α : Type*} (a : α) (f : ℕ → α) : natSeqCons a f 0 = a := rfl
@[simp] theorem natSeqCons_succ {α : Type*} (a : α) (f : ℕ → α) (i : ℕ) : natSeqCons a f (i + 1) = f i := rfl

def HasFinishingChainFrom {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (F : Submodule K (Derivation k K K))
    (X : Desingularization.LogRegularModels.Model k K)
    (π : Desingularization.LogRegularModels.IdealSheaf k K) (Yi : Desingularization.LogRegularModels.Model k K) (sys : StageSystem K CS n) : Prop :=
  ∃ (l : ℕ) (Ys : ℕ → Desingularization.LogRegularModels.Model k K) (cs : ℕ → Desingularization.LogRegularModels.IdealSheaf k K) (e N' : ℕ → ℕ)
    (j : ℕ → Subalgebra k E → Set E) (ss : ℕ → StageSystem K CS n),
    Ys 0 = Yi ∧ ss 0 = sys ∧ (∀ i ≤ l, (ss i).IsStageSystem K P F X π (Ys i)) ∧
    (∀ i < l, Ys (i + 1) = Desingularization.LogRegularModels.normalizedBlowup (Ys i) (cs i) ∧ ∃ v, (ss i).IsMaxValue K v ∧ ¬ IsFinishedValue n v ∧
      StageStepConclusion K P F X π (Ys i) (ss i) v (j i) (e i) (N' i) (cs i) (ss (i + 1))) ∧
    (ss l).AllFinished K

theorem stageSystem_value_mem_wellOrdered {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n} {F : Submodule K (Derivation k K K)}
    {X : Desingularization.LogRegularModels.Model k K}
    {π : Desingularization.LogRegularModels.IdealSheaf k K} {Yi : Desingularization.LogRegularModels.Model k K} {sys : StageSystem K CS n} (hs : sys.IsStageSystem K P F X π Yi)
    {W : Set (List ℚ)}
    (hW : ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M), Δ.rank = ρ + n → Δ.IsLieDatum → q.IsPrime →
      Δ.ideal ≤ q → Δ.invariantAt q ∈ W)
    (a : sys.ι) (q : Ideal (sys.datum a).M) (hq : q.IsPrime) (hk : RingHom.ker (sys.datum a).π ≤ q) :
    (sys.datum a).Δ.invariantAt q ∈ W := by
  obtain ⟨hD, ⟨hr, -⟩, -, -, -, -, hRk, -⟩ := hs.1 a
  exact hW _ q hr hD hq (le_trans hRk hk)

theorem finishedStageChainExists_of_initialStageSystemExists_stageStepExists_maxValueExists (Good : CoverGoodness k E) :
    InitialStageSystemExists Good → StageStepExists Good → MaxValueExists Good → AnyUniverse.InvariantValuesWellOrdered.{u} → FinishedStageChainExists Good := by
  intro h0 hstep hmax hB2 hk hc hE K halg F X π V Y CS hcov ρ n P hP
  obtain ⟨W, hWf, hW⟩ := hB2 (ρ + n)

  have key : ∀ v ∈ W, ∀ (Yi : Desingularization.LogRegularModels.Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
      (∃ W', Statement.RationalCharts.IsNormalizedBlowupModel X π W' ∧ Desingularization.LogRegularModels.IsOpenSubspace Yi W') → sys.IsMaxValue K v → ¬ IsFinishedValue n v →
      HasFinishingChainFrom K P F X π Yi sys := by
    intro v hv
    refine hWf.induction hv (P := fun v => ∀ (Yi : Desingularization.LogRegularModels.Model k K) (sys : StageSystem K CS n),
      sys.IsStageSystem K P F X π Yi → (∃ W', Statement.RationalCharts.IsNormalizedBlowupModel X π W' ∧ Desingularization.LogRegularModels.IsOpenSubspace Yi W') →
      sys.IsMaxValue K v → ¬ IsFinishedValue n v → HasFinishingChainFrom K P F X π Yi sys) ?_
    intro v _ ih Yi sys hs hopen hmx hnf
    obtain ⟨j, e, N', c, sys', hd⟩ := hstep hk hc hE K halg F X π V Y CS hcov P hP Yi sys hs hopen v hmx hnf
    have hs' : sys'.IsStageSystem K P F X π (Desingularization.LogRegularModels.normalizedBlowup Yi c) := hd.2.2.2.2.2.2.2.1
    have hlt : sys'.AllValuesLt K v := hd.2.2.2.2.2.2.2.2.1
    have hopen' : ∃ W', Statement.RationalCharts.IsNormalizedBlowupModel X π W' ∧ Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup Yi c) W' :=
      hd.2.2.2.2.2.2.2.2.2
    have rest : HasFinishingChainFrom K P F X π (Desingularization.LogRegularModels.normalizedBlowup Yi c) sys' := by
      by_cases hfin : sys'.AllFinished K
      · exact ⟨0, fun _ => Desingularization.LogRegularModels.normalizedBlowup Yi c, fun _ => c, fun _ => e, fun _ => N', fun _ => j, fun _ => sys',
          rfl, rfl, fun _ _ => hs', fun i hi => absurd hi (Nat.not_lt_zero _), hfin⟩
      · obtain ⟨v', hmx', hnf'⟩ := hmax hk hc hE K halg F X π V Y CS hcov P hP _ sys' hs' hopen' hfin
        obtain ⟨a, q, hq, hkq, hqv⟩ := hmx'.1
        have hv' : v' ∈ W := hqv ▸ stageSystem_value_mem_wellOrdered K hs' hW a q hq hkq
        have hvv : InvariantLexLt v' v := hqv ▸ hlt a q hq hkq
        exact ih v' hv' hvv _ sys' hs' hopen' hmx' hnf'
    obtain ⟨l, Ys, cs, e', N'', j', ss, hY0, hs0, hall, hstepi, hfin⟩ := rest
    refine ⟨l + 1, natSeqCons Yi Ys, natSeqCons c cs, natSeqCons e e', natSeqCons N' N'', natSeqCons j j', natSeqCons sys ss,
      rfl, rfl, ?_, ?_, hfin⟩
    · intro i hi
      cases i with
      | zero => exact hs
      | succ i => exact hall i (by omega)
    · intro i hi
      cases i with
      | zero =>
        refine ⟨by simp [hY0], v, hmx, hnf, ?_⟩
        simp only [natSeqCons_zero, natSeqCons_succ, hs0]
        exact hd
      | succ i => exact hstepi i (by omega)

  obtain ⟨sys0, hs0, hinit⟩ := h0 hk hc hE K halg F X π V Y CS hcov P hP
  have hopen0 : ∃ W', Statement.RationalCharts.IsNormalizedBlowupModel X π W' ∧ Desingularization.LogRegularModels.IsOpenSubspace Y W' := hcov.2.2.2.2.1
  have hch : HasFinishingChainFrom K P F X π Y sys0 := by
    by_cases hfin : sys0.AllFinished K
    · exact ⟨0, fun _ => Y, fun _ => fun _ => ⊥, fun _ => 0, fun _ => 0, fun _ => fun _ => ∅, fun _ => sys0,
        rfl, rfl, fun _ _ => hs0, fun i hi => absurd hi (Nat.not_lt_zero _), hfin⟩
    · obtain ⟨v, hmx, hnf⟩ := hmax hk hc hE K halg F X π V Y CS hcov P hP Y sys0 hs0 hopen0 hfin
      obtain ⟨a, q, hq, hkq, hqv⟩ := hmx.1
      exact key v (hqv ▸ stageSystem_value_mem_wellOrdered K hs0 hW a q hq hkq) Y sys0 hs0 hopen0 hmx hnf
  obtain ⟨l, Ys, cs, e, N', j, ss, hY0, hss0, hall, hstepi, hfin⟩ := hch

  have hEt0 : ∀ B, IsEtaleChart K (ss 0).charts B ↔ IsEtaleChart K CS.toChartFamily B := by
    rw [hss0]
    intro B
    refine isEtaleChart_iff_of_sameCharts K ⟨fun a => ⟨sys0.pair a, (hinit.1 a).symm⟩, fun c => ?_⟩ B
    obtain ⟨a, ha⟩ := hinit.2 c
    exact ⟨a, by rw [← ha]; exact hinit.1 a⟩
  have hSy0 : ∀ B, IsSystemChart K (ss 0).charts B ↔ IsSystemChart K CS.toChartFamily B := by
    rw [hss0]
    intro B
    refine isSystemChart_iff_of_sameCharts K ⟨fun a => ⟨sys0.pair a, (hinit.1 a).symm⟩, fun c => ?_⟩ B
    obtain ⟨a, ha⟩ := hinit.2 c
    exact ⟨a, by rw [← ha]; exact hinit.1 a⟩
  let S : ResolutionSequence k E K := ⟨l, Ys, cs, e, N', natSeqCons CS.toChartFamily (fun i => (ss (i + 1)).charts K), j⟩
  have hCS : ∀ i, (∀ B, IsEtaleChart K (S.charts i) B ↔ IsEtaleChart K (ss i).charts B) := by
    intro i B
    cases i with
    | zero => exact (hEt0 B).symm
    | succ i => exact Iff.rfl
  have hCSy : ∀ i, (∀ B, IsSystemChart K (S.charts i) B ↔ IsSystemChart K (ss i).charts B) := by
    intro i B
    cases i with
    | zero => exact (hSy0 B).symm
    | succ i => exact Iff.rfl
  refine ⟨S, ss, ⟨hY0, rfl, hss0 ▸ hinit, hall, ?_, ?_⟩, hfin⟩
  · intro i h1 _
    cases i with
    | zero => omega
    | succ i => rfl
  · intro i hi
    obtain ⟨hY, v, hmx, hnf, hd⟩ := hstepi i hi
    refine ⟨(isIdealSheaf_congr_of_same_charts K (hCS i) (hCSy i) _).2 hd.1, ?_, hY, v, hmx, hnf, hd⟩
    have hr : IsRootStep K (ss i).charts (ss (i + 1)).charts (j i) (e i) := hd.2.2.1
    exact (isRootStep_congr_of_same_charts K (hCS i) (hCSy i) _ _ _).2 hr

end Chain

end Foliation.AllRanks.Global.Stages
