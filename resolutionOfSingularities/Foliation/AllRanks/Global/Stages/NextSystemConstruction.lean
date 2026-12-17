import Foliation.AllRanks.Global.Stages.PieceCover

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Mk

def coverElem (K : IntermediateField k E) {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n)
    (H : (a : sys.ι) → Finset (sys.datum a).M) (a : sys.ι) (i : Fin (H a).card) : (sys.datum a).M :=
  ((H a).equivFin.symm i).1

theorem coverElem_mem (K : IntermediateField k E) {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n)
    (H : (a : sys.ι) → Finset (sys.datum a).M) (a : sys.ι) (i : Fin (H a).card) : coverElem K sys H a i ∈ H a :=
  ((H a).equivFin.symm i).2

theorem coverElem_equivFin (K : IntermediateField k E) {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n)
    (H : (a : sys.ι) → Finset (sys.datum a).M) (a : sys.ι) (h : (sys.datum a).M) (hH : h ∈ H a) :
    coverElem K sys H a ((H a).equivFin ⟨h, hH⟩) = h := by
  simp [coverElem]

def nextStageSys (K : IntermediateField k E) {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n)
    (H : (a : sys.ι) → Finset (sys.datum a).M) (T : (a : sys.ι) → Fin (H a).card → Type)
    [fT : ∀ a i, Fintype (T a i)]
    (Dn : (a : sys.ι) → (i : Fin (H a).card) → T a i → StageDatum E (CS.admissibleCover (sys.pair a)) n) : StageSystem K CS n :=
  { ι := Σ a : sys.ι, Σ i : Fin (H a).card, T a i
    fin := inferInstance
    pair := fun x => sys.pair x.1
    datum := fun x => Dn x.1 x.2.1 x.2.2 }

theorem nextStageSys_chart (K : IntermediateField k E) {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n)
    (H : (a : sys.ι) → Finset (sys.datum a).M) (T : (a : sys.ι) → Fin (H a).card → Type)
    [fT : ∀ a i, Fintype (T a i)]
    (Dn : (a : sys.ι) → (i : Fin (H a).card) → T a i → StageDatum E (CS.admissibleCover (sys.pair a)) n)
    (a : sys.ι) (i : Fin (H a).card) (x : T a i) :
    (nextStageSys K sys H T Dn).chart K ⟨a, i, x⟩ = stageDatumChart k (Dn a i x) := rfl

def PieceFamiliesChosen (K : IntermediateField k E) {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ) (j : Subalgebra k E → Set E)
    (H : (a : sys.ι) → Finset (sys.datum a).M) (T : (a : sys.ι) → Fin (H a).card → Type)
    (Dn : (a : sys.ι) → (i : Fin (H a).card) → T a i → StageDatum E (CS.admissibleCover (sys.pair a)) n)
    (ph t : (a : sys.ι) → (i : Fin (H a).card) → T a i → E) : Prop :=
  ∀ a i, (∀ x, (letI := algebraOfLe (P.base_le (sys.pair a));
        (Dn a i x).IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a))
          (CS.chart (sys.pair a)).val.toRingHom) ∧
      IsPieceWith K sys v w N j a (Dn a i x) (ph a i x) (t a i x) ∧ ph a i x ≠ 0 ∧
      ph a i x ∈ j (awayE (sys.chart K a) ((sys.datum a).π (coverElem K sys H a i))) ∧ t a i x ^ (w * N) = ph a i x ∧
      stageDatumChart k (Dn a i x) = rootChart (awayE (sys.chart K a) ((sys.datum a).π (coverElem K sys H a i)))
        (j (awayE (sys.chart K a) ((sys.datum a).π (coverElem K sys H a i)))) (ph a i x) (t a i x)) ∧
    j (awayE (sys.chart K a) ((sys.datum a).π (coverElem K sys H a i))) =
      spanIn (awayE (sys.chart K a) ((sys.datum a).π (coverElem K sys H a i))) (Set.range (ph a i)) ∧
    Nonempty (T a i)

theorem coverElem_mem_chart (K : IntermediateField k E) {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n)
    (H : (a : sys.ι) → Finset (sys.datum a).M) (a : sys.ι) (i : Fin (H a).card) :
    (sys.datum a).π (coverElem K sys H a i) ∈ sys.chart K a :=
  self_le_normE _ (Algebra.subset_adjoin ⟨_, rfl⟩)

theorem nextChartsAreRootCharts_nextStageSys (K : IntermediateField k E) {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ) (j : Subalgebra k E → Set E) (e : ℕ)
    (H : (a : sys.ι) → Finset (sys.datum a).M) (T : (a : sys.ι) → Fin (H a).card → Type)
    [fT : ∀ a i, Fintype (T a i)]
    (Dn : (a : sys.ι) → (i : Fin (H a).card) → T a i → StageDatum E (CS.admissibleCover (sys.pair a)) n)
    (ph t : (a : sys.ι) → (i : Fin (H a).card) → T a i → E)
    (hOld : ∀ a, IsEtaleChart K (sys.charts K) (sys.chart K a))
    (hg0 : ∀ a i, (sys.datum a).π (coverElem K sys H a i) ≠ 0) (hF : PieceFamiliesChosen K P sys v w N j H T Dn ph t) (he : e = w * N) :
    NextChartsAreRootCharts K sys (nextStageSys K sys H T Dn) j e := by
  rintro ⟨a, i, x⟩
  obtain ⟨-, -, hph0, hphj, ht, hch⟩ := (hF a i).1 x
  refine ⟨a, (sys.datum a).π (coverElem K sys H a i), coverElem_mem_chart K sys H a i, hg0 a i,
    CentreLocus.isEtaleChart_awayE K (hOld a) (coverElem_mem_chart K sys H a i) (hg0 a i),
    isSystemChart_awayE_member K (sys.charts K) a (coverElem_mem_chart K sys H a i) (hg0 a i), ph a i x, hphj, hph0, t a i x,
    by rw [he]; exact ht, ?_⟩
  rw [nextStageSys_chart]
  exact hch

theorem membersAreStages_nextStageSys (K : IntermediateField k E) {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ) (j : Subalgebra k E → Set E)
    (H : (a : sys.ι) → Finset (sys.datum a).M) (T : (a : sys.ι) → Fin (H a).card → Type)
    [fT : ∀ a i, Fintype (T a i)]
    (Dn : (a : sys.ι) → (i : Fin (H a).card) → T a i → StageDatum E (CS.admissibleCover (sys.pair a)) n)
    (ph t : (a : sys.ι) → (i : Fin (H a).card) → T a i → E) (hF : PieceFamiliesChosen K P sys v w N j H T Dn ph t) :
    MembersAreStages K P (nextStageSys K sys H T Dn) := by
  rintro ⟨a, i, x⟩
  exact ((hF a i).1 x).1

theorem nextStageSys_piece (K : IntermediateField k E) {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ) (j : Subalgebra k E → Set E)
    (H : (a : sys.ι) → Finset (sys.datum a).M) (T : (a : sys.ι) → Fin (H a).card → Type)
    [fT : ∀ a i, Fintype (T a i)]
    (Dn : (a : sys.ι) → (i : Fin (H a).card) → T a i → StageDatum E (CS.admissibleCover (sys.pair a)) n)
    (ph t : (a : sys.ι) → (i : Fin (H a).card) → T a i → E) (hF : PieceFamiliesChosen K P sys v w N j H T Dn ph t) :
    ∀ a', ∃ a, sys.pair a = (nextStageSys K sys H T Dn).pair a' ∧ IsPiece K sys v w N j a ((nextStageSys K sys H T Dn).datum a') := by
  rintro ⟨a, i, x⟩
  exact ⟨a, rfl, ph a i x, t a i x, ((hF a i).1 x).2.1⟩

end Mk

set_option maxHeartbeats 4000000 in

theorem pointsUnderChartPrimes_nextStageSys (Good : CoverGoodness k E) (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K)
    (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K)
    (hctx : StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c) (w N : ℕ) (he : e = w * N) (hwN : 1 ≤ w * N)
    (H : (a : sys.ι) → Finset (sys.datum a).M) (T : (a : sys.ι) → Fin (H a).card → Type)
    [fT : ∀ a i, Fintype (T a i)]
    (Dn : (a : sys.ι) → (i : Fin (H a).card) → T a i → StageDatum E (CS.admissibleCover (sys.pair a)) n)
    (ph t : (a : sys.ι) → (i : Fin (H a).card) → T a i → E)
    (hg0 : ∀ a i, (sys.datum a).π (coverElem K sys H a i) ≠ 0)
    (hHcov : ∀ a (q : Ideal (sys.datum a).M), q.IsPrime → RingHom.ker (sys.datum a).π ≤ q → ∃ h ∈ H a, h ∉ q)
    (hF : PieceFamiliesChosen K P sys v w N j H T Dn ph t) :
    PointsUnderChartPrimes K (normalizedBlowup Yi c) (nextStageSys K sys H T Dn) := by
  classical
  have hYi := NextSystem.points_local_integrallyClosed_fraction Good K F X π V Y CS P Yi sys v j e N' c hctx
  have hKO := NextSystem.base_le_fracE_oldChart Good K F X π V Y CS P Yi sys v j e N' c hctx
  have hfinO := NextSystem.finiteDimensional_oldChart Good K F X π V Y CS P Yi sys v j e N' c hctx
  have hOld := stageCharts_isEtaleChart Good K F X π V Y CS P Yi sys v j e N' c hctx
  obtain ⟨hk, hk0, hE, hKE, -, -, hSys, -, -, -, hJ, -, hCo, -⟩ := hctx
  haveI := hk
  have hcov0 : ∀ R ∈ Yi, ∃ a, ∃ Q : Ideal (sys.chart K a), Q.IsPrime ∧ LiesOverPoint K (sys.chart K a) Q R :=
    hSys.2.1.2
  have hz0 : ∀ a (Q : Ideal (sys.chart K a)), Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K (sys.chart K a) Q R →
      ∃ M : Ideal (integralClosureIn K R (IntermediateField.adjoin k (sys.chart K a : Set E))), M.IsMaximal ∧
        locE (sys.chart K a) Q = locE (integralClosureIn K R (IntermediateField.adjoin k (sys.chart K a : Set E))) M :=
    hSys.2.2.2.2.2.1
  have hLIC0 : LocalIntegralClosureRelations K Yi sys j N' c := hCo.2.2.2.2
  have hN' : 0 < N' := hCo.2.1
  have hId : IsIdealSheaf K (sys.charts K) j := hJ.1
  have hg := coverElem_mem_chart K sys H
  have hpcov : ∀ a (Q : Ideal (sys.chart K a)), Q.IsPrime → ∃ p : (Σ a : sys.ι, Fin (H a).card),
      ∃ _ : p.1 = a, (sys.datum p.1).π (coverElem K sys H p.1 p.2) ∉ idealSet Q := by
    intro a Q hQ
    let πc : (sys.datum a).M →+* sys.chart K a :=
      (sys.datum a).π.codRestrict (sys.chart K a) (fun m => self_le_normE _ (Algebra.subset_adjoin ⟨m, rfl⟩))
    haveI := hQ
    have hq : (Q.comap πc).IsPrime := Ideal.comap_isPrime πc Q
    have hker : RingHom.ker (sys.datum a).π ≤ Q.comap πc := by
      intro m hm
      rw [RingHom.mem_ker] at hm
      rw [Ideal.mem_comap]
      have h0 : πc m = 0 := Subtype.ext hm
      rw [h0]
      exact Q.zero_mem
    obtain ⟨h0, hh0H, hh0q⟩ := hHcov a _ hq hker
    refine ⟨⟨a, (H a).equivFin ⟨h0, hh0H⟩⟩, rfl, ?_⟩
    show (sys.datum a).π (coverElem K sys H a ((H a).equivFin ⟨h0, hh0H⟩)) ∉ idealSet Q
    rw [coverElem_equivFin K sys H a h0 hh0H]
    intro hmem
    obtain ⟨hx, hxQ⟩ := CentreLocus.mem_idealSet_iff.1 hmem
    exact hh0q (show πc h0 ∈ Q from hxQ)
  let Fs : (Σ a : sys.ι, Fin (H a).card) → Finset E := fun p => Finset.univ.image (ph p.1 p.2)
  let sf : (Σ a : sys.ι, Fin (H a).card) → E → E := fun p F =>
    if hx : ∃ x, ph p.1 p.2 x = F then t p.1 p.2 hx.choose else 0
  have hFs : ∀ p, (Fs p : Set E) = Set.range (ph p.1 p.2) := fun p => by
    simp only [Fs, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hmemFs : ∀ p F, F ∈ Fs p → ∃ x, ph p.1 p.2 x = F := fun p F hF' => by
    have hF'' : F ∈ (Fs p : Set E) := hF'
    rw [hFs p] at hF''
    exact hF''
  have hjp : ∀ p : (Σ a : sys.ι, Fin (H a).card),
      j (awayE (sys.chart K p.1) ((sys.datum p.1).π (coverElem K sys H p.1 p.2))) =
        spanIn (awayE (sys.chart K p.1) ((sys.datum p.1).π (coverElem K sys H p.1 p.2))) (j (sys.chart K p.1)) :=
    fun p => hId.2.1.1 _ (hOld p.1) (isSystemChart_member K (sys.charts K) p.1) _ (hg p.1 p.2) (hg0 p.1 p.2)
  have hjI : ∀ p : (Σ a : sys.ι, Fin (H a).card),
      ∃ I : Ideal (awayE (sys.chart K p.1) ((sys.datum p.1).π (coverElem K sys H p.1 p.2))),
        j (awayE (sys.chart K p.1) ((sys.datum p.1).π (coverElem K sys H p.1 p.2))) = idealSet I :=
    fun p => (hId.1 _ (CentreLocus.isEtaleChart_awayE K (hOld p.1) (hg p.1 p.2) (hg0 p.1 p.2))
      (isSystemChart_awayE_member K (sys.charts K) p.1 (hg p.1 p.2) (hg0 p.1 p.2))).1
  have hFsj : ∀ p : (Σ a : sys.ι, Fin (H a).card),
      (Fs p : Set E) ⊆ j (awayE (sys.chart K p.1) ((sys.datum p.1).π (coverElem K sys H p.1 p.2))) := fun p => by
    rw [hFs p]
    rintro _ ⟨x, rfl⟩
    exact ((hF p.1 p.2).1 x).2.2.2.1
  have hjspan : ∀ p : (Σ a : sys.ι, Fin (H a).card),
      j (awayE (sys.chart K p.1) ((sys.datum p.1).π (coverElem K sys H p.1 p.2))) =
        spanIn (awayE (sys.chart K p.1) ((sys.datum p.1).π (coverElem K sys H p.1 p.2))) (Fs p) := fun p => by
    rw [hFs p]
    exact (hF p.1 p.2).2.1
  have hFs0 : ∀ p : (Σ a : sys.ι, Fin (H a).card), ∃ F ∈ Fs p, F ≠ 0 := fun p => by
    obtain ⟨x⟩ := (hF p.1 p.2).2.2
    exact ⟨ph p.1 p.2 x, Finset.mem_image_of_mem _ (Finset.mem_univ x), ((hF p.1 p.2).1 x).2.2.1⟩
  have hs : ∀ p : (Σ a : sys.ι, Fin (H a).card), ∀ F ∈ Fs p, sf p F ^ e = F := fun p F hF' => by
    have hx := hmemFs p F hF'
    have hsf : sf p F = t p.1 p.2 hx.choose := dif_pos hx
    rw [hsf, he, ((hF p.1 p.2).1 hx.choose).2.2.2.2.1]
    exact hx.choose_spec
  have hcomplete : ∀ p : (Σ a : sys.ι, Fin (H a).card), ∀ F ∈ Fs p, F ≠ 0 → ∃ a',
      (nextStageSys K sys H T Dn).chart K a' = rootChart (awayE (sys.chart K p.1) ((sys.datum p.1).π (coverElem K sys H p.1 p.2)))
        (j (awayE (sys.chart K p.1) ((sys.datum p.1).π (coverElem K sys H p.1 p.2)))) F (sf p F) := fun p F hF' _ => by
    have hx := hmemFs p F hF'
    have hsf : sf p F = t p.1 p.2 hx.choose := dif_pos hx
    refine ⟨⟨p.1, p.2, hx.choose⟩, ?_⟩
    rw [nextStageSys_chart, hsf]
    exact ((hF p.1 p.2).1 hx.choose).2.2.2.2.2.trans (by rw [hx.choose_spec])
  have key := pointsUnderChartPrimes_of_pieces (Yi := Yi) (c := c) (N' := N') (e := e) (ι0 := sys.ι)
    (ι := Σ a : sys.ι, Fin (H a).card) (ι' := (nextStageSys K sys H T Dn).ι) K hk0 hE hKE hN' (by rw [he]; omega) hYi
    (sys.chart K) j hKO hfinO hcov0 hz0 hLIC0
    (fun p : (Σ a : sys.ι, Fin (H a).card) => p.1)
    (fun p : (Σ a : sys.ι, Fin (H a).card) => (sys.datum p.1).π (coverElem K sys H p.1 p.2))
    (fun p : (Σ a : sys.ι, Fin (H a).card) => hg p.1 p.2) (fun p : (Σ a : sys.ι, Fin (H a).card) => hg0 p.1 p.2)
    hpcov hjp hjI Fs sf hFsj hjspan hFs0 hs ((nextStageSys K sys H T Dn).chart K) hcomplete
  exact key

set_option maxHeartbeats 4000000 in

theorem exists_nextStageSys (Good : CoverGoodness k E) (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K)
    (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K)
    (hctx : StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c)
    (w N : ℕ) (hw : 1 ≤ w) (hN : 1 ≤ N) (hcov : HasChartInputCoverOnClass.{u} v w N) (he : e = w * N)
    (hJs : ChartIdealIsGluedRees K sys v j N) :
    ∃ sys' : StageSystem K CS n, NextChartsAreRootCharts K sys sys' j e ∧ MembersAreStages K P sys' ∧ PointsUnderChartPrimes K (normalizedBlowup Yi c) sys' ∧
      ∀ a', ∃ a, sys.pair a = sys'.pair a' ∧ IsPiece K sys v w N j a (sys'.datum a') := by
  have hOld := stageCharts_isEtaleChart Good K F X π V Y CS P Yi sys v j e N' c hctx
  have hctx' := hctx
  obtain ⟨-, -, hE, -, -, hPres, hSys, -, hMax, -, hJ, -, -, -⟩ := hctx'
  haveI := hE
  have hwN : 1 ≤ w * N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  choose Js hRees hJsP hjB using hJs
  have hcovA := fun a => exists_piece_cover K sys v w N hcov hMax a (hSys.1 a).1
  choose H hHok hHcov using hcovA
  have hg0 : ∀ a i, (sys.datum a).π (coverElem K sys H a i) ≠ 0 := fun a i => (hHok a _ (coverElem_mem K sys H a i)).1
  have hfam : ∀ a (i : Fin (H a).card), PieceFamilyData K P sys v w N j a (coverElem K sys H a i) := fun a i =>
    exists_pieceFamily K P F X π hPres sys v w N j a (hSys.1 a) hwN hJ.1 (hOld a) (Js a) (hJsP a) (hjB a) (coverElem K sys H a i)
      (hg0 a i) (hHok a _ (coverElem_mem K sys H a i)).2
  choose T fT Dn ph t hprop hspan hne using hfam
  letI : ∀ a i, Fintype (T a i) := fT
  have hF : PieceFamiliesChosen K P sys v w N j H T Dn ph t := fun a i => ⟨hprop a i, hspan a i, hne a i⟩
  exact ⟨nextStageSys K sys H T Dn, nextChartsAreRootCharts_nextStageSys K P sys v w N j e H T Dn ph t hOld hg0 hF he,
    membersAreStages_nextStageSys K P sys v w N j H T Dn ph t hF,
    pointsUnderChartPrimes_nextStageSys Good K F X π V Y CS P Yi sys v j e N' c hctx w N he hwN H T Dn ph t hg0 hHcov hF,
    nextStageSys_piece K P sys v w N j H T Dn ph t hF⟩

theorem zeroLocusLiesOverZ_of_chartIdeals (K : IntermediateField k E) {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n}
    {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K} {Yi : Model k K} {sys : StageSystem K CS n}
    {v : List ℚ} {j : Subalgebra k E → Set E}
    (hsys : sys.IsStageSystem K P F X π Yi) (hmax : sys.IsMaxValue K v) (hfin : ¬ IsFinishedValue n v)
    (hJs : ∃ N : ℕ, ChartIdealIsGluedRees K sys v j N) :
    ZeroLocusLiesOverZ K X π sys j := by
  intro a Q hQ hjQ hoff
  have hmem : ∀ m, (sys.datum a).π m ∈ sys.chart K a := fun m =>
    self_le_normE _ (Algebra.subset_adjoin (Set.mem_range_self m))
  let φ : (sys.datum a).M →+* sys.chart K a := (sys.datum a).π.codRestrict (sys.chart K a) hmem
  let q : Ideal (sys.datum a).M := Q.comap φ
  have hq : ∀ m, m ∈ q ↔ (sys.datum a).π m ∈ idealSet Q := by
    intro m
    constructor
    · intro h
      exact ⟨φ m, h, rfl⟩
    · rintro ⟨x, hx, hxe⟩
      have hx' : x = φ m := Subtype.ext hxe
      show φ m ∈ Q
      rw [← hx']
      exact hx
  have hqp : q.IsPrime := by
    have := hQ
    exact Ideal.comap_isPrime φ Q
  have hker : RingHom.ker (sys.datum a).π ≤ q := by
    intro m hm
    rw [hq]
    rw [RingHom.mem_ker] at hm
    rw [hm]
    exact ⟨0, Q.zero_mem, by simp⟩
  have hF : IsFinishedValue n ((sys.datum a).Δ.invariantAt q) := hsys.2.2.2.2.2.2.1 a Q hQ hoff q hq
  have hle := hmax.2 a q hqp hker
  have hnlt : ¬ InvariantLexLt v ((sys.datum a).Δ.invariantAt q) := not_invariantLexLt_swap_of_invariantLexLe hle
  obtain ⟨N, hJsN⟩ := hJs
  obtain ⟨Js, -, hT, hjeq⟩ := hJsN a
  have htriv : FiltrationTrivialAt q Js :=
    (hT q hqp (fun h => hnlt h.2)).2 (fun h => hfin (by rw [← h.2]; exact hF))
  obtain ⟨f, hf, hfq⟩ := SetLike.not_le_iff_exists.mp (htriv (N : ℚ))
  have hfj : (sys.datum a).π f ∈ j (sys.chart K a) := by
    rw [hjeq]
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  exact hfq ((hq f).2 (hjQ hfj))

end Foliation.AllRanks.Global.Stages

end
