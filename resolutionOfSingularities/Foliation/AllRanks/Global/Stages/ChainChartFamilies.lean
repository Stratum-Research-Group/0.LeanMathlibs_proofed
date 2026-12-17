import Foliation.AllRanks.Global.Stages.StageSystemAssembly

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

section Same

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

def SameCharts (C1 C2 : ChartFamily k E) : Prop :=
  (∀ c, ∃ c', C2.chart c' = C1.chart c) ∧ ∀ c', ∃ c, C1.chart c = C2.chart c'

theorem SameCharts.refl (C : ChartFamily k E) : SameCharts C C := ⟨fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩

theorem SameCharts.forall_of_forall {C1 C2 : ChartFamily k E} (h : SameCharts C1 C2) {Φ : Subalgebra k E → Prop}
    (hΦ : ∀ c, Φ (C2.chart c)) : ∀ c, Φ (C1.chart c) := by
  intro c
  obtain ⟨c', hc'⟩ := h.1 c
  rw [← hc']
  exact hΦ c'

theorem SameCharts.exists_iff {C1 C2 : ChartFamily k E} (h : SameCharts C1 C2) (Φ : Subalgebra k E → Prop) :
    (∃ c, Φ (C1.chart c)) ↔ ∃ c, Φ (C2.chart c) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c', hc'⟩ := h.1 c
    exact ⟨c', by rw [hc']; exact hc⟩
  · rintro ⟨c', hc'⟩
    obtain ⟨c, hc⟩ := h.2 c'
    exact ⟨c, by rw [hc]; exact hc'⟩

theorem isEtaleChart_iff_of_sameCharts {C1 C2 : ChartFamily k E} (h : SameCharts C1 C2) (B : Subalgebra k E) :
    IsEtaleChart K C1 B ↔ IsEtaleChart K C2 B := by
  constructor
  · rintro ⟨h0, hf, hQ⟩
    refine ⟨h0, hf, fun Q hQp => ?_⟩
    obtain ⟨c, σ, B'', Q'', rest⟩ := hQ Q hQp
    obtain ⟨c', hc'⟩ := h.1 c
    exact ⟨c', σ, B'', Q'', by rw [hc']; exact rest⟩
  · rintro ⟨h0, hf, hQ⟩
    refine ⟨h0, hf, fun Q hQp => ?_⟩
    obtain ⟨c', σ, B'', Q'', rest⟩ := hQ Q hQp
    obtain ⟨c, hc⟩ := h.2 c'
    exact ⟨c, σ, B'', Q'', by rw [hc]; exact rest⟩

theorem isSystemChart_iff_of_sameCharts {C1 C2 : ChartFamily k E} (h : SameCharts C1 C2) (B : Subalgebra k E) :
    IsSystemChart K C1 B ↔ IsSystemChart K C2 B := by
  constructor
  · rintro ⟨c, σ, g, hg, hg0, hB⟩
    obtain ⟨c', hc'⟩ := h.1 c
    exact ⟨c', σ, g, by rw [hc']; exact hg, hg0, by rw [hc']; exact hB⟩
  · rintro ⟨c', σ, g, hg, hg0, hB⟩
    obtain ⟨c, hc⟩ := h.2 c'
    exact ⟨c, σ, g, by rw [hc]; exact hg, hg0, by rw [hc]; exact hB⟩

theorem coversCoarse_of_sameCharts {C1 C2 : ChartFamily k E} (h : SameCharts C1 C2) {Y : Model k K}
    (hc : CoversCoarse K Y C2) : CoversCoarse K Y C1 :=
  ⟨h.forall_of_forall (Φ := fun B => ∀ Q : Ideal B, Q.IsPrime → ∃ R ∈ Y, LiesOverPoint K B Q R) hc.1,
   fun R hR => (h.exists_iff (fun B => ∃ Q : Ideal B, Q.IsPrime ∧ LiesOverPoint K B Q R)).2 (hc.2 R hR)⟩

end Same

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem sameCharts_of_isStageChain {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n} {F : Submodule K (Derivation k K K)}
    {X : Model k K} {π : IdealSheaf k K}
    {Y : Model k K} {S : ResolutionSequence k E K} {sys : ℕ → StageSystem K CS n} (hS : IsStageChain K P F X π Y S sys) :
    ∀ i ≤ S.length, SameCharts (S.charts i) ((sys i).charts K) := by
  obtain ⟨-, hCS0, hinit, -, hCSi, -⟩ := hS
  intro i hi
  cases i with
  | zero =>
    rw [hCS0]
    refine ⟨fun c => ?_, fun a => ⟨(sys 0).pair a, (hinit.1 a).symm⟩⟩
    obtain ⟨a, ha⟩ := hinit.2 c
    exact ⟨a, by rw [← ha]; exact hinit.1 a⟩
  | succ m =>
    rw [hCSi (m + 1) (by omega) hi]
    exact SameCharts.refl _

theorem normalizedBlowupSequence_of_isStageChain {Good : CoverGoodness k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}
    {V Y : Model k K} {CS : ChartSystem k E K} (hcov : IsCoveredPair K Good F X π V Y CS) {ρ n : ℕ}
    {P : PresentationSystem K CS ρ n} {S : ResolutionSequence k E K} {sys : ℕ → StageSystem K CS n}
    (hS : IsStageChain K P F X π Y S sys) : StagesAreNormalizedBlowups K X π S := by
  have hsame := sameCharts_of_isStageChain K hS
  obtain ⟨hY0, hCS0, -, hsys, -, hstep⟩ := hS
  refine ⟨fun i hi => ⟨?_, ?_, ?_, ?_⟩, fun i hi => ?_⟩
  ·
    cases i with
    | zero => rw [hY0]; exact hcov.2.2.2.2.1
    | succ m =>
      obtain ⟨-, -, hY, v, -, -, hd⟩ := hstep m (by omega)
      rw [hY]
      exact hd.2.2.2.2.2.2.2.2.2
  ·
    cases i with
    | zero =>
      rw [hCS0]
      intro c
      exact (hcov.2.2.2.2.2.2.2.2.1 c).2.2.2.2.2.2.1
    | succ m =>
      obtain ⟨-, hroot, -⟩ := hstep m (by omega)
      intro c'
      obtain ⟨B, hB, hBs, ph, hph, hph0, s, hs, heq⟩ := hroot.2.1 c'
      rw [heq]
      exact (hroot.2.2 B hB hBs ph hph hph0 s hs).1
  · exact coversCoarse_of_sameCharts K (hsame i hi) (hsys i hi).2.1
  · exact (hsame i hi).forall_of_forall
      (Φ := fun B => ∀ Q : Ideal B, Q.IsPrime → PrimeOffZ K X π B Q → EtaleOverCoarseAt K (S.coarseSpace i) B (idealSet Q))
      (hsys i hi).2.2.1
  · obtain ⟨hIO, -, hY, v, -, -, hd⟩ := hstep i hi
    have hs := hsame i (le_of_lt hi)
    refine ⟨hIO, hd.2.2.2.1, hY, hd.2.2.2.2.1, fun B hB hBs => hd.2.2.2.2.2.1 B ((isEtaleChart_iff_of_sameCharts K hs B).1 hB) ((isSystemChart_iff_of_sameCharts K hs B).1 hBs),
      fun R hR => ?_⟩
    rw [hd.2.2.2.2.2.2.1 R hR]
    exact (hs.exists_iff (fun B => ∃ Q : Ideal B, Q.IsPrime ∧ LiesOverPoint K B Q R ∧ S.center i B ⊆ idealSet Q)).symm

def ChainCentersOverNonEtaleLocus (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys → CenterOverNonEtaleLocus K X π CS S

def ChainStepIsoWhereUnit (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys → StepIsoWhereCenterUnit K S

theorem stageChainResolutionProperties_of_chainCentersOverNonEtaleLocus_chainStepIsoWhereUnit (Good : CoverGoodness k E) (hNE : ChainCentersOverNonEtaleLocus Good) (hIso : ChainStepIsoWhereUnit Good) : StageChainResolutionProperties Good := by
  intro hk hc hE K halg F X π V Y CS hcov ρ n P hP S sys hS
  exact ⟨normalizedBlowupSequence_of_isStageChain K hcov hS, hNE hk hc hE K halg F X π V Y CS hcov P hP S sys hS,
    hIso hk hc hE K halg F X π V Y CS hcov P hP S sys hS⟩

end Foliation.AllRanks.Global.Stages
