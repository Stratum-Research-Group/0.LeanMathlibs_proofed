import Foliation.AllRanks.Global.Stages.StageSystemAssembly
import Foliation.AllRanks.Resolution.PolynomialExamples
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealDefinitions

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

theorem equivInvariantPair_zero_two : EquivInvariantPair (0, [2]) (1, [1, 2]) := ⟨1, 0, rfl, rfl⟩

theorem isFinishedValue_examples : IsFinishedValue 1 [1] ∧ ¬ IsFinishedValue 1 [2] := by
  refine ⟨List.prefix_refl _, ?_⟩
  rintro ⟨t, ht⟩
  have := congrArg List.head? ht
  norm_num at this

def eulerDerivation : IntDerivation ℚ[X] := ((X : ℚ[X]) • (Polynomial.derivative' (R := ℚ))).restrictScalars ℤ

theorem eulerDerivation_apply (f : ℚ[X]) : eulerDerivation f = X * derivative f := by
  change ((X : ℚ[X]) • (Polynomial.derivative' (R := ℚ))) f = X * derivative f
  rw [Derivation.smul_apply, smul_eq_mul]
  rfl

theorem isLogDerivationPair_polynomial : IsLogDerivationPair (A := ℚ[X]) (B := ℚ[X]) (ρ := 1) (n := 0) (fun _ => eulerDerivation) (fun _ _ _ => 0)
    (Ideal.span {X}) (fun i => i.elim0) where
  isDomain_source := inferInstance
  isDomain_target := inferInstance
  isNoetherianRing_source := inferInstance
  natCast_isUnit := fun m hm => by
    rw [← _root_.map_natCast Polynomial.C]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm))
  injective_algebraMap := fun x y h => h
  isAlgebraic := inferInstance
  adjoin_eq_top := Algebra.eq_top_iff.2 fun x => by
    simpa using Subalgebra.algebraMap_mem (Algebra.adjoin ℚ[X] (Set.range (fun i : Fin 0 => i.elim0 : Fin 0 → ℚ[X]))) x
  lie_eq_sum := fun _ _ _ => by simp
  logarithmic := fun _ x _ => by
    rw [eulerDerivation_apply]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton X))
  linearIndependent := fun c hc => by
    funext i
    have h := hc X
    simp [eulerDerivation_apply] at h
    fin_cases i
    simpa using h

def polynomialPointedDatum : PointedDatum ℚ := ⟨ℚ[X], Examples.lineDatumX, 1, Polynomial.evalRingHom 0⟩

theorem polynomialPointedDatum_isDatumWithIdealInKer : polynomialPointedDatum.IsDatumWithIdealInKer := by
  refine ⟨Examples.lineDatum_isLieDatum _, ?_⟩
  show Ideal.span {X} ≤ RingHom.ker (Polynomial.evalRingHom (0 : ℚ))
  rw [Ideal.span_le, Set.singleton_subset_iff]
  simp

theorem moveZigzag_polynomialPointedDatum : MoveZigzag polynomialPointedDatum polynomialPointedDatum := MoveZigzag.refl _ polynomialPointedDatum_isDatumWithIdealInKer

theorem chartsQuasiFiniteSeparated_of_isSys.{w} {k E : Type w} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n} {F : Submodule K (Derivation k K K)}
    {X : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K}
    {Yi : Desingularization.LogRegularModels.Model k K} {sys : StageSystem K CS n} (hs : sys.IsStageSystem K P F X π Yi) : ChartsQuasiFiniteSeparated K Yi (sys.charts K) :=
  ⟨fun a Q hQ R hR hl => hs.2.2.2.2.2.1 a Q hQ R hR hl,
    fun a a' σ P' hP' => ⟨(hs.2.2.2.2.1 a a' σ P' hP').1, (hs.2.2.2.2.1 a a' σ P' hP').2.1⟩⟩

theorem resolutionFromStageSteps_holds.{w} {k E : Type w} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) :
    ResolutionFromStageSteps Good := by
  intro hPres hChain hEnd hP6 hP7 hk hc hE K halg F X π V Y CS hcov
  obtain ⟨ρ, n, P, hP⟩ := hPres hk hc hE K halg F X π V Y CS hcov
  obtain ⟨S, sys, hS, hfin⟩ := hChain hk hc hE K halg F X π V Y CS hcov P hP
  obtain ⟨h1p, h2, h2p⟩ := hP6 hk hc hE K halg F X π V Y CS hcov P hP S sys hS
  refine ⟨S, hS.1, hS.2.1, fun i hi => (hS.2.2.2.2.2 i hi).2.1,
    hEnd hk hc hE K halg F X π V Y CS hcov P hP S sys hS hfin, h1p, h2, h2p,
    hP7 hk hc hE K halg F X π V Y CS hcov P hP S sys hS, ?_⟩

  unfold StagesQuasiFiniteSeparated
  intro i hi
  cases i with
  | zero =>
    rw [hS.1, hS.2.1]
    exact ⟨hcov.2.2.2.2.2.2.2.2.2.2.2.2, fun c c' σ P' hP' => (hcov.2.2.2.2.2.2.2.2.2.2.1 c c' σ).1 P' hP'⟩
  | succ i =>
    rw [hS.2.2.2.2.1 (i + 1) (by omega) hi]
    exact chartsQuasiFiniteSeparated_of_isSys K (hS.2.2.2.1 (i + 1) hi)

section GoodPP1

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def goodFnOfIsGood : CoverGoodness k E := fun K F X π C => InvariantIdeals.IsFoliationGood K F C (idealOnChart K X π C)

theorem goodFnOfIsGood_iff (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K)
    (π : Desingularization.LogRegularModels.IdealSheaf k K) (C : Subalgebra k E) :
    goodFnOfIsGood K F X π C ↔ InvariantIdeals.IsFoliationGood K F C (idealOnChart K X π C) := Iff.rfl

theorem resolutionFromStageSteps_goodFnOfIsGood : ResolutionFromStageSteps (goodFnOfIsGood (k := k) (E := E)) := resolutionFromStageSteps_holds _

end GoodPP1

section Chain

variable {k E : Type} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem isEtaleChart_congr_charts {CS CS' : ChartFamily k E} (h1 : ∀ c, ∃ c', CS'.chart c' = CS.chart c)
    (h2 : ∀ c', ∃ c, CS.chart c = CS'.chart c') (B : Subalgebra k E) :
    IsEtaleChart K CS B ↔ IsEtaleChart K CS' B := by
  constructor
  · rintro ⟨h, hf, hQ⟩
    refine ⟨h, hf, fun Q hQp => ?_⟩
    obtain ⟨c, σ, B'', Q'', rest⟩ := hQ Q hQp
    obtain ⟨c', hc'⟩ := h1 c
    exact ⟨c', σ, B'', Q'', by rw [hc']; exact rest⟩
  · rintro ⟨h, hf, hQ⟩
    refine ⟨h, hf, fun Q hQp => ?_⟩
    obtain ⟨c', σ, B'', Q'', rest⟩ := hQ Q hQp
    obtain ⟨c, hc⟩ := h2 c'
    exact ⟨c, σ, B'', Q'', by rw [hc]; exact rest⟩

theorem isSystemChart_congr_charts {CS CS' : ChartFamily k E} (h1 : ∀ c, ∃ c', CS'.chart c' = CS.chart c)
    (h2 : ∀ c', ∃ c, CS.chart c = CS'.chart c') (B : Subalgebra k E) :
    IsSystemChart K CS B ↔ IsSystemChart K CS' B := by
  constructor
  · rintro ⟨c, σ, g, hg, hg0, hB⟩
    obtain ⟨c', hc'⟩ := h1 c
    exact ⟨c', σ, g, by rw [hc']; exact hg, hg0, by rw [hc']; exact hB⟩
  · rintro ⟨c', σ, g, hg, hg0, hB⟩
    obtain ⟨c, hc⟩ := h2 c'
    exact ⟨c, σ, g, by rw [hc]; exact hg, hg0, by rw [hc]; exact hB⟩

theorem isIdealSheaf_congr_charts {CS CS' : ChartFamily k E} (hEt : ∀ B, IsEtaleChart K CS B ↔ IsEtaleChart K CS' B)
    (hSy : ∀ B, IsSystemChart K CS B ↔ IsSystemChart K CS' B)
    (j : Subalgebra k E → Set E) : IsIdealSheaf K CS j ↔ IsIdealSheaf K CS' j := by
  unfold IsIdealSheaf
  simp only [hEt, hSy]

theorem isRootStep_congr_charts {CS CS' : ChartFamily k E} (hEt : ∀ B, IsEtaleChart K CS B ↔ IsEtaleChart K CS' B)
    (hSy : ∀ B, IsSystemChart K CS B ↔ IsSystemChart K CS' B)
    (CS'' : ChartFamily k E) (j : Subalgebra k E → Set E) (e : ℕ) :
    IsRootStep K CS CS'' j e ↔ IsRootStep K CS' CS'' j e := by
  unfold IsRootStep
  simp only [hEt, hSy]

def seqCons {α : Type*} (a : α) (f : ℕ → α) : ℕ → α
  | 0 => a
  | i + 1 => f i

@[simp] theorem seqCons_zero {α : Type*} (a : α) (f : ℕ → α) : seqCons a f 0 = a := rfl
@[simp] theorem seqCons_succ {α : Type*} (a : α) (f : ℕ → α) (i : ℕ) : seqCons a f (i + 1) = f i := rfl

def FinishedChainFrom {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (F : Submodule K (Derivation k K K))
    (X : Desingularization.LogRegularModels.Model k K)
    (π : Desingularization.LogRegularModels.IdealSheaf k K) (Yi : Desingularization.LogRegularModels.Model k K) (sys : StageSystem K CS n) : Prop :=
  ∃ (l : ℕ) (Ys : ℕ → Desingularization.LogRegularModels.Model k K) (cs : ℕ → Desingularization.LogRegularModels.IdealSheaf k K) (e N' : ℕ → ℕ)
    (j : ℕ → Subalgebra k E → Set E) (ss : ℕ → StageSystem K CS n),
    Ys 0 = Yi ∧ ss 0 = sys ∧ (∀ i ≤ l, (ss i).IsStageSystem K P F X π (Ys i)) ∧
    (∀ i < l, Ys (i + 1) = Desingularization.LogRegularModels.normalizedBlowup (Ys i) (cs i) ∧ ∃ v, (ss i).IsMaxValue K v ∧ ¬ IsFinishedValue n v ∧
      StageStepConclusion K P F X π (Ys i) (ss i) v (j i) (e i) (N' i) (cs i) (ss (i + 1))) ∧
    (ss l).AllFinished K

theorem stageValue_mem_of_forall_inv_mem {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n} {F : Submodule K (Derivation k K K)}
    {X : Desingularization.LogRegularModels.Model k K}
    {π : Desingularization.LogRegularModels.IdealSheaf k K} {Yi : Desingularization.LogRegularModels.Model k K} {sys : StageSystem K CS n} (hs : sys.IsStageSystem K P F X π Yi)
    {W : Set (List ℚ)}
    (hW : ∀ {M : Type} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M), Δ.rank = ρ + n → Δ.IsLieDatum → q.IsPrime →
      Δ.ideal ≤ q → Δ.invariantAt q ∈ W)
    (a : sys.ι) (q : Ideal (sys.datum a).M) (hq : q.IsPrime) (hk : RingHom.ker (sys.datum a).π ≤ q) :
    (sys.datum a).Δ.invariantAt q ∈ W := by
  obtain ⟨hD, ⟨hr, -⟩, -, -, -, -, hRk, -⟩ := hs.1 a
  exact hW _ q hr hD hq (le_trans hRk hk)

theorem finishedStageChainExists_of_steps (Good : CoverGoodness k E) :
    InitialStageSystemExists Good → StageStepExists Good → MaxValueExists Good → InvariantValuesWellOrdered → FinishedStageChainExists Good := by
  intro h0 hstep hmax hB2 hk hc hE K halg F X π V Y CS hcov ρ n P hP
  obtain ⟨W, hWf, hW⟩ := hB2 (ρ + n)

  have key : ∀ v ∈ W, ∀ (Yi : Desingularization.LogRegularModels.Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
      (∃ W', Statement.RationalCharts.IsNormalizedBlowupModel X π W' ∧ Desingularization.LogRegularModels.IsOpenSubspace Yi W') → sys.IsMaxValue K v → ¬ IsFinishedValue n v →
      FinishedChainFrom K P F X π Yi sys := by
    intro v hv
    refine hWf.induction hv (P := fun v => ∀ (Yi : Desingularization.LogRegularModels.Model k K) (sys : StageSystem K CS n),
      sys.IsStageSystem K P F X π Yi → (∃ W', Statement.RationalCharts.IsNormalizedBlowupModel X π W' ∧ Desingularization.LogRegularModels.IsOpenSubspace Yi W') →
      sys.IsMaxValue K v → ¬ IsFinishedValue n v → FinishedChainFrom K P F X π Yi sys) ?_
    intro v _ ih Yi sys hs hopen hmx hnf
    obtain ⟨j, e, N', c, sys', hd⟩ := hstep hk hc hE K halg F X π V Y CS hcov P hP Yi sys hs hopen v hmx hnf
    have hs' : sys'.IsStageSystem K P F X π (Desingularization.LogRegularModels.normalizedBlowup Yi c) := hd.2.2.2.2.2.2.2.1
    have hlt : sys'.AllValuesLt K v := hd.2.2.2.2.2.2.2.2.1
    have hopen' : ∃ W', Statement.RationalCharts.IsNormalizedBlowupModel X π W' ∧ Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup Yi c) W' :=
      hd.2.2.2.2.2.2.2.2.2
    have rest : FinishedChainFrom K P F X π (Desingularization.LogRegularModels.normalizedBlowup Yi c) sys' := by
      by_cases hfin : sys'.AllFinished K
      · exact ⟨0, fun _ => Desingularization.LogRegularModels.normalizedBlowup Yi c, fun _ => c, fun _ => e, fun _ => N', fun _ => j, fun _ => sys',
          rfl, rfl, fun _ _ => hs', fun i hi => absurd hi (Nat.not_lt_zero _), hfin⟩
      · obtain ⟨v', hmx', hnf'⟩ := hmax hk hc hE K halg F X π V Y CS hcov P hP _ sys' hs' hopen' hfin
        obtain ⟨a, q, hq, hkq, hqv⟩ := hmx'.1
        have hv' : v' ∈ W := hqv ▸ stageValue_mem_of_forall_inv_mem K hs' hW a q hq hkq
        have hvv : InvariantLexLt v' v := hqv ▸ hlt a q hq hkq
        exact ih v' hv' hvv _ sys' hs' hopen' hmx' hnf'
    obtain ⟨l, Ys, cs, e', N'', j', ss, hY0, hs0, hall, hstepi, hfin⟩ := rest
    refine ⟨l + 1, seqCons Yi Ys, seqCons c cs, seqCons e e', seqCons N' N'', seqCons j j', seqCons sys ss,
      rfl, rfl, ?_, ?_, hfin⟩
    · intro i hi
      cases i with
      | zero => exact hs
      | succ i => exact hall i (by omega)
    · intro i hi
      cases i with
      | zero =>
        refine ⟨by simp [hY0], v, hmx, hnf, ?_⟩
        simp only [seqCons_zero, seqCons_succ, hs0]
        exact hd
      | succ i => exact hstepi i (by omega)

  obtain ⟨sys0, hs0, hinit⟩ := h0 hk hc hE K halg F X π V Y CS hcov P hP
  have hopen0 : ∃ W', Statement.RationalCharts.IsNormalizedBlowupModel X π W' ∧ Desingularization.LogRegularModels.IsOpenSubspace Y W' := hcov.2.2.2.2.1
  have hch : FinishedChainFrom K P F X π Y sys0 := by
    by_cases hfin : sys0.AllFinished K
    · exact ⟨0, fun _ => Y, fun _ => fun _ => ⊥, fun _ => 0, fun _ => 0, fun _ => fun _ => ∅, fun _ => sys0,
        rfl, rfl, fun _ _ => hs0, fun i hi => absurd hi (Nat.not_lt_zero _), hfin⟩
    · obtain ⟨v, hmx, hnf⟩ := hmax hk hc hE K halg F X π V Y CS hcov P hP Y sys0 hs0 hopen0 hfin
      obtain ⟨a, q, hq, hkq, hqv⟩ := hmx.1
      exact key v (hqv ▸ stageValue_mem_of_forall_inv_mem K hs0 hW a q hq hkq) Y sys0 hs0 hopen0 hmx hnf
  obtain ⟨l, Ys, cs, e, N', j, ss, hY0, hss0, hall, hstepi, hfin⟩ := hch

  have hEt0 : ∀ B, IsEtaleChart K (ss 0).charts B ↔ IsEtaleChart K CS.toChartFamily B := by
    rw [hss0]
    refine isEtaleChart_congr_charts K (fun a => ⟨sys0.pair a, (hinit.1 a).symm⟩) (fun c => ?_)
    obtain ⟨a, ha⟩ := hinit.2 c
    exact ⟨a, by rw [← ha]; exact hinit.1 a⟩
  have hSy0 : ∀ B, IsSystemChart K (ss 0).charts B ↔ IsSystemChart K CS.toChartFamily B := by
    rw [hss0]
    refine isSystemChart_congr_charts K (fun a => ⟨sys0.pair a, (hinit.1 a).symm⟩) (fun c => ?_)
    obtain ⟨a, ha⟩ := hinit.2 c
    exact ⟨a, by rw [← ha]; exact hinit.1 a⟩
  let S : ResolutionSequence k E K := ⟨l, Ys, cs, e, N', seqCons CS.toChartFamily (fun i => (ss (i + 1)).charts K), j⟩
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
    refine ⟨(isIdealSheaf_congr_charts K (hCS i) (hCSy i) _).2 hd.1, ?_, hY, v, hmx, hnf, hd⟩
    have hr : IsRootStep K (ss i).charts (ss (i + 1)).charts (j i) (e i) := hd.2.2.1
    exact (isRootStep_congr_charts K (hCS i) (hCSy i) _ _ _).2 hr

end Chain

end Foliation.AllRanks.Global.Stages

end
