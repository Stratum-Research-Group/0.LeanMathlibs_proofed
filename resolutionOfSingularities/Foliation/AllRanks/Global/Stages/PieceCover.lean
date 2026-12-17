import Foliation.AllRanks.Global.Stages.PieceFamilies
import Foliation.AllRanks.Global.Stages.NextChartsCover
import Foliation.AllRanks.Global.Stages.NextSystemPreviousCharts
import Foliation.AllRanks.Global.Stages.SystemChartLocalization
import Foliation.AllRanks.Global.Stages.InvariantOrderAndLocalization
import Foliation.AllRanks.Global.Stages.UnitIdealLocusEtaleChart

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def IsPieceOfKind (K : IntermediateField k E) {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) (v : List ℚ)
    (w N : ℕ) (a : sys.ι) (h : (sys.datum a).M) : Prop :=
  (∀ P : Ideal (sys.datum a).M, P.IsPrime → (sys.datum a).Δ.ideal ≤ P → h ∉ P → InvariantLexLt ((sys.datum a).Δ.invariantAt P) v) ∨
  ∃ Dh : Fin (sys.datum a).Δ.rank → IntDerivation (Localization.Away h),
    (sys.datum a).Δ.CompatibleDerivations (algebraMap (sys.datum a).M (Localization.Away h)) Dh ∧
    ∃ ci : BlowupChartData (Localization.Away h) (sys.datum a).Δ.rank, ci.ChartHypotheses (localizedDatum (sys.datum a) h Dh) rfl v ∧ ci.denominator = w ∧ ci.exponent = N

def PieceFamilyData (K : IntermediateField k E) {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ) (j : Subalgebra k E → Set E) (a : sys.ι) (h : (sys.datum a).M) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (Dn : T → StageDatum E (CS.admissibleCover (sys.pair a)) n) (ph t : T → E),
    (∀ x, (letI := algebraOfLe (P.base_le (sys.pair a));
        (Dn x).IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom) ∧
      IsPieceWith K sys v w N j a (Dn x) (ph x) (t x) ∧ ph x ≠ 0 ∧
      ph x ∈ j (awayE (sys.chart K a) ((sys.datum a).π h)) ∧ t x ^ (w * N) = ph x ∧
      stageDatumChart k (Dn x) = rootChart (awayE (sys.chart K a) ((sys.datum a).π h))
        (j (awayE (sys.chart K a) ((sys.datum a).π h))) (ph x) (t x)) ∧
    j (awayE (sys.chart K a) ((sys.datum a).π h)) = spanIn (awayE (sys.chart K a) ((sys.datum a).π h)) (Set.range ph) ∧
    Nonempty T

theorem exists_piece_cover (K : IntermediateField k E) {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n)
    (v : List ℚ) (w N : ℕ) (hcov : HasChartInputCoverOnClass.{u} v w N) (hMax : sys.IsMaxValue K v) (a : sys.ι)
    (hΔ : (sys.datum a).Δ.IsLieDatum) :
    ∃ H : Finset (sys.datum a).M, (∀ h ∈ H, (sys.datum a).π h ≠ 0 ∧ IsPieceOfKind K sys v w N a h) ∧
      ∀ q : Ideal (sys.datum a).M, q.IsPrime → RingHom.ker (sys.datum a).π ≤ q → ∃ h ∈ H, h ∉ q := by
  have hCW : HasChartInputCover.{u} v w N := hcov 0 0 v ⟨0, 0, rfl, rfl⟩
  obtain ⟨H, hHS, hH⟩ := exists_finset_avoiding_primes (RingHom.ker (sys.datum a).π)
    {h | (sys.datum a).π h ≠ 0 ∧ IsPieceOfKind K sys v w N a h} (by
      intro q hq hker
      have hle := hMax.2 a q hq hker
      have hnot : ¬ ((sys.datum a).Δ.ideal ≤ q ∧ InvariantLexLt v ((sys.datum a).Δ.invariantAt q)) :=
        fun h' => not_invariantLexLt_swap_of_invariantLexLe hle h'.2
      have hne : ∀ h, h ∉ q → (sys.datum a).π h ≠ 0 := fun h hq' h0 => hq' (hker h0)
      rcases hCW (sys.datum a).Δ hΔ q hq hnot with ⟨h, hq', hk2⟩ | ⟨-, -, h, hq', Dh, hc, ci, hci, hw, hN⟩
      · exact ⟨h, ⟨hne h hq', Or.inl hk2⟩, hq'⟩
      · exact ⟨h, ⟨hne h hq', Or.inr ⟨Dh, hc, ci, hci, hw, hN⟩⟩, hq'⟩)
  exact ⟨H, fun h hh => hHS hh, hH⟩

set_option maxHeartbeats 4000000 in

theorem exists_pieceFamily (K : IntermediateField k E) [IsAlgClosed E] {CS : ChartSystem k E K} {ρ n : ℕ}
    (P : PresentationSystem K CS ρ n) (F0 : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (hPres : P.IsPresentation K F0 X π) (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ) (j : Subalgebra k E → Set E)
    (a : sys.ι)
    (hSt : letI := algebraOfLe (P.base_le (sys.pair a));
      (sys.datum a).IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom)
    (hwN : 1 ≤ w * N) (hId : IsIdealSheaf K (sys.charts K) j) (hEt : IsEtaleChart K (sys.charts K) (sys.chart K a))
    (Js : ℚ → Ideal (sys.datum a).M)
    (hJs : ∀ P' : Ideal (sys.datum a).M, P'.IsPrime → ¬ ((sys.datum a).Δ.ideal ≤ P' ∧ InvariantLexLt v ((sys.datum a).Δ.invariantAt P')) →
      (((sys.datum a).Δ.ideal ≤ P' ∧ (sys.datum a).Δ.invariantAt P' = v → FiltrationEqAt P' Js ((sys.datum a).Δ.terminalReesAt P')) ∧
        (¬ ((sys.datum a).Δ.ideal ≤ P' ∧ (sys.datum a).Δ.invariantAt P' = v) → FiltrationTrivialAt P' Js)))
    (hjB : j (sys.chart K a) = spanIn (sys.chart K a) ((sys.datum a).π '' (Js N : Set (sys.datum a).M)))
    (h : (sys.datum a).M) (hh : (sys.datum a).π h ≠ 0) (hkind : IsPieceOfKind K sys v w N a h) :
    PieceFamilyData K P sys v w N j a h := by
  have hg : (sys.datum a).π h ∈ sys.chart K a := self_le_normE _ (Algebra.subset_adjoin ⟨h, rfl⟩)
  have hEth : IsEtaleChart K (sys.charts K) (awayE (sys.chart K a) ((sys.datum a).π h)) :=
    CentreLocus.isEtaleChart_awayE K hEt hg hh
  have hSysh : IsSystemChart K (sys.charts K) (awayE (sys.chart K a) ((sys.datum a).π h)) :=
    isSystemChart_awayE_member K (sys.charts K) a hg hh
  have hjBh : j (awayE (sys.chart K a) ((sys.datum a).π h)) =
      spanIn (awayE (sys.chart K a) ((sys.datum a).π h)) ((sys.datum a).π '' (Js N : Set (sys.datum a).M)) := by
    rw [hId.2.1.1 _ hEt (isSystemChart_member K (sys.charts K) a) _ hg hh, hjB]
    show ((Submodule.span _ (spanIn (sys.chart K a) _) : Submodule _ E) : Set E) = _
    rw [span_spanIn (subalgebra_le_awayE _ _)]
    rfl
  rcases hkind with hk2 | ⟨Dh, hcomp, ci, hci, hw, hN⟩
  · obtain ⟨Dh, hcomp, -⟩ := exists_datum_localization (sys.datum a).Δ hSt.1 h
    exact lowInvPiece_family K P F0 X π hPres sys v w N j a hSt h hh Dh hcomp hk2 hwN Js hJs hjBh
  · letI := algebraOfLe (P.base_le (sys.pair a))
    have hLoc := stageLocalizationIsStage (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom
      (P.polyAction (sys.pair a)) (sys.datum a) hSt h hh Dh hcomp
    have hlift : ∀ m, localizedHom (sys.datum a) h hh (algebraMap (sys.datum a).M (Localization.Away h) m) = (sys.datum a).π m :=
      fun m => IsLocalization.Away.lift_eq h (isUnit_iff_ne_zero.mpr hh) m
    have hid := rootPiece_ideal_eq (sys.datum a).Δ hSt.1 (algebraMap (sys.datum a).M (Localization.Away h)) Dh hcomp hLoc.1
      (sys.datum a).π (localizedHom (sys.datum a) h hh) hlift hLoc.2.2.2.2.2.2.1 v ci hci Js hJs
      (awayE (sys.chart K a) ((sys.datum a).π h)) (localizedHom_mem (k := k) (sys.datum a) h hh)
    have hjB' : j (awayE (sys.chart K a) ((sys.datum a).π h)) = spanIn (awayE (sys.chart K a) ((sys.datum a).π h))
        (localizedHom (sys.datum a) h hh '' (ci.reesIdeal ci.exponent : Set (Localization.Away h))) := by
      rw [hid, hN, hjBh]
    exact rootPiece_family K P F0 X π hPres sys v w N j a hSt h hh Dh hcomp ci hci hw hN (by omega) hjB'
      (hId.1 _ hEth hSysh).2

end Foliation.AllRanks.Global.Stages

end
