import Foliation.AllRanks.Global.Stages.NextSystemPieceFacts

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Global.Stages.NextSystem

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem localizedHom_algebraMap {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n) (h : D.M) (hh : D.π h ≠ 0) (m : D.M) :
    localizedHom D h hh (algebraMap D.M (Localization.Away h) m) = D.π m :=
  IsLocalization.Away.lift_eq h (isUnit_iff_ne_zero.mpr hh) m

set_option maxHeartbeats 1000000 in

theorem isRootChartPiece_spec {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (F : Submodule K (Derivation k K K))
    (X : Model k K) (π : IdealSheaf k K) (hPres : P.IsPresentation K F X π) (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ)
    (j : Subalgebra k E → Set E) (a : sys.ι)
    (hSt : letI := algebraOfLe (P.base_le (sys.pair a));
      (sys.datum a).IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom)
    (h : (sys.datum a).M) (hh : (sys.datum a).π h ≠ 0) (Dh : Fin (sys.datum a).Δ.rank → IntDerivation (Localization.Away h))
    (hcomp : (sys.datum a).Δ.CompatibleDerivations (algebraMap (sys.datum a).M (Localization.Away h)) Dh)
    {A' : Type u} [CommRing A'] (Dn : StageDatum E A' n) (ph t : E)
    (hk : IsRootChartPiece (sys.chart K a) j (sys.datum a) h hh Dh v w N Dn ph t) :
    ∃ ψ : (sys.datum a).M →+* Dn.M, (∀ m, Dn.π (ψ m) = (sys.datum a).π m) ∧
      (∀ q : Ideal Dn.M, q.IsPrime → RingHom.ker Dn.π ≤ q → InvariantLexLt (Dn.Δ.invariantAt q) v) ∧
      (∀ q : Ideal Dn.M, q.IsPrime → RingHom.ker Dn.π ≤ q → InvariantLexLt ((sys.datum a).Δ.invariantAt (q.comap ψ)) v →
        Dn.Δ.invariantAt q = (sys.datum a).Δ.invariantAt (q.comap ψ)) ∧
      sys.chart K a ≤ stageDatumChart k Dn := by
  letI := algebraOfLe (P.base_le (sys.pair a))
  obtain ⟨hPair, hPA, -⟩ := hPres (sys.pair a)
  have hinj : Function.Injective (CS.chart (sys.pair a)).val.toRingHom := Subtype.val_injective
  have hLoc := stageLocalizationIsStage (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom
    (P.polyAction (sys.pair a)) (sys.datum a) hSt h hh Dh hcomp
  obtain ⟨ci, hph, hHyp, hw, hN, hph0, Dt, D1, π1, hExt, hCD, hπ1, hπ1s, ht, ⟨ε, hr, hD, hR, hπ⟩, -, hch⟩ := hk
  have hF : localizedHom (sys.datum a) h hh ci.radicand ≠ 0 := hph ▸ hph0
  have ht' : t ^ (ci.denominator * ci.exponent) = localizedHom (sys.datum a) h hh ci.radicand := by rw [hw, hN, ht, hph]
  obtain ⟨π1', -, -, huniq, hstage, -, -⟩ := stepOnContactChart (P.δ (sys.pair a)) (P.structConst (sys.pair a)) (P.logIdeal (sys.pair a))
    (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom hPair hinj (P.polyAction (sys.pair a)) hPA _ hLoc rfl ci v hHyp hF t ht'
  have he : π1 = π1' := huniq π1 hπ1 hπ1s
  obtain ⟨hst1, hdrop⟩ := hstage Dt hExt D1 hCD
  obtain ⟨hDat1, -, -, -, -, -, hRk1, -⟩ := hst1
  obtain ⟨hDat0, -, -, -, -, -, hRk0, -⟩ := hSt
  have hDatL := hLoc.1
  have hRkL := hLoc.2.2.2.2.2.2.1
  let ψ : (sys.datum a).M →+* Dn.M := (ε : ci.chartRing →+* Dn.M).comp
    ((algebraMap (Localization.Away h) ci.chartRing).comp (algebraMap (sys.datum a).M (Localization.Away h)))
  have hψ : ∀ m, Dn.π (ψ m) = (sys.datum a).π m := by
    intro m
    show Dn.π (ε (algebraMap (Localization.Away h) ci.chartRing (algebraMap (sys.datum a).M (Localization.Away h) m))) = _
    rw [hπ, hπ1, NextSystem.localizedHom_algebraMap]
  have hker : ∀ q : Ideal Dn.M, RingHom.ker Dn.π ≤ q → RingHom.ker π1' ≤ q.comap (ε : ci.chartRing →+* Dn.M) := by
    intro q hq x hx
    apply hq
    show Dn.π (ε x) = 0
    rw [hπ, he]
    exact hx
  refine ⟨ψ, hψ, ?_, ?_, ?_⟩
  · intro q hq hk
    rw [inv_map_ringEquiv D1 Dn.Δ ε hr hD hR hDat1 q hq (hRk1.trans (hker q hk))]
    exact hdrop _ (Ideal.comap_isPrime _ _) (hker q hk)
  · intro q hq hk hlt
    have hR1 : D1.ideal ≤ q.comap (ε : ci.chartRing →+* Dn.M) := hRk1.trans (hker q hk)
    rw [inv_map_ringEquiv D1 Dn.Δ ε hr hD hR hDat1 q hq hR1]
    have hq0 : q.comap ψ = ((q.comap (ε : ci.chartRing →+* Dn.M)).comap (algebraMap (Localization.Away h) ci.chartRing)).comap
        (algebraMap (sys.datum a).M (Localization.Away h)) := rfl
    refine Eq.trans ?_ (congrArg (sys.datum a).Δ.invariantAt hq0).symm
    rw [hq0] at hlt
    have hq1 : (q.comap (ε : ci.chartRing →+* Dn.M)).IsPrime := Ideal.comap_isPrime _ _
    have hqh : ((q.comap (ε : ci.chartRing →+* Dn.M)).comap (algebraMap (Localization.Away h) ci.chartRing)).IsPrime :=
      Ideal.comap_isPrime _ _
    have hRq0 : (sys.datum a).Δ.ideal ≤ ((q.comap (ε : ci.chartRing →+* Dn.M)).comap (algebraMap (Localization.Away h) ci.chartRing)).comap
        (algebraMap (sys.datum a).M (Localization.Away h)) := fun x hx =>
      hk (show Dn.π (ψ x) = 0 by rw [hψ]; exact hRk0 hx)
    have eL := (StageComparison.invariantBaseChange (sys.datum a).Δ (algebraMap (sys.datum a).M (Localization.Away h)) Dh
      (((q.comap (ε : ci.chartRing →+* Dn.M)).comap (algebraMap (Localization.Away h) ci.chartRing)).comap
        (algebraMap (sys.datum a).M (Localization.Away h)))
      ((q.comap (ε : ci.chartRing →+* Dn.M)).comap (algebraMap (Localization.Away h) ci.chartRing))
      hDat0 hDatL hcomp (Ideal.comap_isPrime _ _) hRq0 hqh rfl).2.1
    have hltL : InvariantLexLt ((localizedDatum (sys.datum a) h Dh).invariantAt
        ((q.comap (ε : ci.chartRing →+* Dn.M)).comap (algebraMap (Localization.Away h) ci.chartRing))) v := by
      show InvariantLexLt (((sys.datum a).Δ.baseChange (algebraMap (sys.datum a).M (Localization.Away h)) Dh).invariantAt
        ((q.comap (ε : ci.chartRing →+* Dn.M)).comap (algebraMap (Localization.Away h) ci.chartRing))) v
      rw [eL]; exact hlt
    have hR1' : ci.chartIdeal (localizedDatum (sys.datum a) h Dh) ≤ q.comap (ε : ci.chartRing →+* Dn.M) := by
      obtain ⟨-, -, -, hRR⟩ := hCD
      exact fun x hx => hR1 (by rw [hRR]; exact hx)
    have hs : ci.radicalInChart ∉ q.comap (ε : ci.chartRing →+* Dn.M) :=
      (chart_eq_base_near_of_invariantLexLt (localizedDatum (sys.datum a) h Dh) rfl ci v hHyp _ hq1 hR1' hltL).1 ci.radical_mem_chartRing
    have e1 : D1.invariantAt (q.comap (ε : ci.chartRing →+* Dn.M)) = (localizedDatum (sys.datum a) h Dh).invariantAt
        ((q.comap (ε : ci.chartRing →+* Dn.M)).comap (algebraMap (Localization.Away h) ci.chartRing)) :=
      inv_eq_inv_comap_of_radical_notMem StageComparison.invariantBaseChange (localizedDatum (sys.datum a) h Dh) rfl ci v hHyp Dt hExt D1 hCD
        (q.comap (ε : ci.chartRing →+* Dn.M)) hq1 hR1 hs
    rw [e1]
    exact eL
  · rw [show stageDatumChart k Dn = _ from hch]
    exact (le_awayE _ _).trans (le_rootChart _ _ _ _)

theorem isTrivialPiece_spec {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (F : Submodule K (Derivation k K K))
    (X : Model k K) (π : IdealSheaf k K) (hPres : P.IsPresentation K F X π) (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ)
    (hw : 1 ≤ w) (hN : 1 ≤ N) (j : Subalgebra k E → Set E) (a : sys.ι)
    (hSt : letI := algebraOfLe (P.base_le (sys.pair a));
      (sys.datum a).IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom)
    (h : (sys.datum a).M) (hh : (sys.datum a).π h ≠ 0) (Dh : Fin (sys.datum a).Δ.rank → IntDerivation (Localization.Away h))
    (hcomp : (sys.datum a).Δ.CompatibleDerivations (algebraMap (sys.datum a).M (Localization.Away h)) Dh)
    {A' : Type u} [CommRing A'] (Dn : StageDatum E A' n) (ph t : E)
    (hk : IsTrivialPiece (sys.chart K a) j (sys.datum a) h hh Dh v w N Dn ph t) :
    ∃ ψ : (sys.datum a).M →+* Dn.M, (∀ m, Dn.π (ψ m) = (sys.datum a).π m) ∧
      (∀ q : Ideal Dn.M, q.IsPrime → RingHom.ker Dn.π ≤ q → InvariantLexLt (Dn.Δ.invariantAt q) v) ∧
      (∀ q : Ideal Dn.M, q.IsPrime → RingHom.ker Dn.π ≤ q → InvariantLexLt ((sys.datum a).Δ.invariantAt (q.comap ψ)) v →
        Dn.Δ.invariantAt q = (sys.datum a).Δ.invariantAt (q.comap ψ)) ∧
      sys.chart K a ≤ stageDatumChart k Dn := by
  letI := algebraOfLe (P.base_le (sys.pair a))
  obtain ⟨hPair, hPA, -⟩ := hPres (sys.pair a)
  have hinj : Function.Injective (CS.chart (sys.pair a)).val.toRingHom := Subtype.val_injective
  have hLoc := stageLocalizationIsStage (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom
    (P.polyAction (sys.pair a)) (sys.datum a) hSt h hh Dh hcomp
  obtain ⟨-, -, hlt, D1, π1, hCompat, hπ1, -, ⟨ε, hr, hD, hR, hπ⟩, -, hch⟩ := hk
  have hwN : 1 ≤ w * N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨π1', -, -, hst, hdrop⟩ := stepOnTrivialChart (P.δ (sys.pair a)) (P.structConst (sys.pair a)) (P.logIdeal (sys.pair a))
    (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom hPair hinj (P.polyAction (sys.pair a)) hPA _ hLoc v (w * N) hwN hlt
    D1 hCompat
  have hΔ1 := hst.1
  obtain ⟨hDat0, -, -, -, -, -, hRk0, -⟩ := hSt
  have hDatL := hLoc.1
  have hRkL := hLoc.2.2.2.2.2.2.1
  let al1 := algebraMap (Localization.Away h) (RootAdjoinedRing (w * N) (1 : Localization.Away h))
  let ψ : (sys.datum a).M →+* Dn.M := (ε : RootAdjoinedRing (w * N) (1 : Localization.Away h) →+* Dn.M).comp
    (al1.comp (algebraMap (sys.datum a).M (Localization.Away h)))
  have hψ : ∀ m, Dn.π (ψ m) = (sys.datum a).π m := by
    intro m
    show Dn.π (ε (al1 (algebraMap (sys.datum a).M (Localization.Away h) m))) = _
    rw [hπ, hπ1, NextSystem.localizedHom_algebraMap]
  have hRq : ∀ q : Ideal Dn.M, RingHom.ker Dn.π ≤ q →
      (localizedDatum (sys.datum a) h Dh).ideal ≤ (q.comap (ε : RootAdjoinedRing (w * N) (1 : Localization.Away h) →+* Dn.M)).comap al1 := by
    intro q hq x hx
    apply hq
    show Dn.π (ε (al1 x)) = 0
    rw [hπ, hπ1]
    exact hRkL hx
  have hRq1 : ∀ q : Ideal Dn.M, RingHom.ker Dn.π ≤ q →
      ((localizedDatum (sys.datum a) h Dh).baseChange al1 D1).ideal ≤ q.comap (ε : RootAdjoinedRing (w * N) (1 : Localization.Away h) →+* Dn.M) :=
    fun q hq => Ideal.map_le_iff_le_comap.2 (hRq q hq)
  refine ⟨ψ, hψ, ?_, ?_, ?_⟩
  · intro q hq hk
    rw [inv_map_ringEquiv ((localizedDatum (sys.datum a) h Dh).baseChange al1 D1) Dn.Δ ε hr hD hR hΔ1 q hq (hRq1 q hk)]
    exact hdrop _ (Ideal.comap_isPrime _ _) (hRq1 q hk)
  · intro q hq hk _
    rw [inv_map_ringEquiv ((localizedDatum (sys.datum a) h Dh).baseChange al1 D1) Dn.Δ ε hr hD hR hΔ1 q hq (hRq1 q hk)]
    have hRqh := hRq q hk
    have hRq0 : (sys.datum a).Δ.ideal ≤ q.comap ψ := by
      intro x hx
      apply hk
      show Dn.π (ψ x) = 0
      rw [hψ]
      exact hRk0 hx
    have hq0 : q.comap ψ = ((q.comap (ε : RootAdjoinedRing (w * N) (1 : Localization.Away h) →+* Dn.M)).comap al1).comap
        (algebraMap (sys.datum a).M (Localization.Away h)) := rfl
    rw [hq0] at hRq0 ⊢
    generalize hq1def : q.comap (ε : RootAdjoinedRing (w * N) (1 : Localization.Away h) →+* Dn.M) = q1 at hRqh hRq0 ⊢
    have hq1 : q1.IsPrime := hq1def ▸ Ideal.comap_isPrime _ _
    generalize hqhdef : q1.comap al1 = qh at hRqh hRq0 ⊢
    have hqh : qh.IsPrime := hqhdef ▸ Ideal.comap_isPrime _ _
    have eL := (StageComparison.invariantBaseChange (sys.datum a).Δ (algebraMap (sys.datum a).M (Localization.Away h)) Dh
      (qh.comap (algebraMap (sys.datum a).M (Localization.Away h))) qh
      hDat0 hDatL hcomp (Ideal.comap_isPrime _ _) hRq0 hqh rfl).2.1
    have e1 := (StageComparison.invariantBaseChange (localizedDatum (sys.datum a) h Dh) al1 D1 qh q1 hDatL hΔ1 hCompat hqh hRqh hq1
      hqhdef).2.1
    rw [e1]
    exact eL
  · rw [show stageDatumChart k Dn = _ from hch]
    exact (le_awayE _ _).trans (le_rootChart _ _ _ _)

end Foliation.AllRanks.Global.Stages.NextSystem

end
