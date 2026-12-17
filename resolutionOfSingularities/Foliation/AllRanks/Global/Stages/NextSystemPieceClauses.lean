import Foliation.AllRanks.Global.Stages.NextSystemPieceKinds

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Global.Stages.NextSystem

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem isPiece_spec {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (F : Submodule K (Derivation k K K))
    (X : Model k K) (π : IdealSheaf k K) (hPres : P.IsPresentation K F X π) (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ)
    (hw : 1 ≤ w) (hN : 1 ≤ N) (j : Subalgebra k E → Set E) (a : sys.ι)
    (hSt : letI := algebraOfLe (P.base_le (sys.pair a));
      (sys.datum a).IsStage (P.polyAction (sys.pair a)) (P.logIdeal (sys.pair a)) (P.generators (sys.pair a)) (CS.chart (sys.pair a)).val.toRingHom)
    {A' : Type u} [CommRing A'] (Dn : StageDatum E A' n) (hp : IsPiece K sys v w N j a Dn) :
    ∃ ψ : (sys.datum a).M →+* Dn.M, (∀ m, Dn.π (ψ m) = (sys.datum a).π m) ∧
      (∀ q : Ideal Dn.M, q.IsPrime → RingHom.ker Dn.π ≤ q → InvariantLexLt (Dn.Δ.invariantAt q) v) ∧
      (∀ q : Ideal Dn.M, q.IsPrime → RingHom.ker Dn.π ≤ q → InvariantLexLt ((sys.datum a).Δ.invariantAt (q.comap ψ)) v →
        Dn.Δ.invariantAt q = (sys.datum a).Δ.invariantAt (q.comap ψ)) ∧
      sys.chart K a ≤ stageDatumChart k Dn := by
  obtain ⟨ph, t, h, hh, Dh, hcomp, hk1 | hk2⟩ := hp
  · exact isRootChartPiece_spec K P F X π hPres sys v w N j a hSt h hh Dh hcomp Dn ph t hk1
  · exact isTrivialPiece_spec K P F X π hPres sys v w N hw hN j a hSt h hh Dh hcomp Dn ph t hk2

theorem invariantLexLt_of_finished_of_invariantLexLe {n : ℕ} {x v : List ℚ} (hx : IsFinishedValue n x) (hle : InvariantLexLe x v) (hv : ¬ IsFinishedValue n v) :
    InvariantLexLt x v := by
  rcases hle with h | h
  · exact absurd (h ▸ hx) hv
  · exact h

theorem invariant_drops_on_piece (Good : CoverGoodness k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (V Y : Model k K) (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K)
    (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K)
    (hctx : StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c) (w N : ℕ) (hw : 1 ≤ w) (hN : 1 ≤ N) (a : sys.ι)
    {A' : Type u} [CommRing A'] (Dn : StageDatum E A' n) (hp : IsPiece K sys v w N j a Dn) :
    ∀ q : Ideal Dn.M, q.IsPrime → RingHom.ker Dn.π ≤ q → InvariantLexLt (Dn.Δ.invariantAt q) v := by
  obtain ⟨-, -, -, -, -, hPres, hsys, -⟩ := hctx
  obtain ⟨ψ, -, hL, -, -⟩ := isPiece_spec K P F X π hPres sys v w N hw hN j a (hsys.1 a) Dn hp
  exact hL

theorem piece_finished_offZ (Good : CoverGoodness k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (V Y : Model k K) (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K)
    (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K)
    (hctx : StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c) (w N : ℕ) (hw : 1 ≤ w) (hN : 1 ≤ N) (a : sys.ι)
    {A' : Type u} [CommRing A'] (Dn : StageDatum E A' n) (hp : IsPiece K sys v w N j a Dn) :
    ∀ Q : Ideal (stageDatumChart k Dn), Q.IsPrime → PrimeOffZ K X π (stageDatumChart k Dn) Q →
      ∀ q : Ideal Dn.M, (∀ m, m ∈ q ↔ Dn.π m ∈ idealSet Q) → IsFinishedValue n (Dn.Δ.invariantAt q) := by
  intro Q hQ hoff q hqiff
  obtain ⟨hk, h0, -, -, hCP, hPres, hsys, hW, hmax, hfin, -⟩ := hctx
  haveI := hk
  haveI := h0
  have hX : IsNormalVariety X := hCP.2.1
  obtain ⟨W, ⟨J', hJ'X, -, hWeq, -⟩, hYW⟩ := hW
  have hYX : ∀ R1 ∈ Yi, ∃ R2 ∈ X, Dominates R1 R2 := by
    intro R1 hR1
    have hR1W : R1 ∈ W := hYW.1 hR1
    rw [hWeq] at hR1W
    obtain ⟨R2, hR2, -, -, -, -, -, -, hd⟩ := hR1W
    exact ⟨R2, hR2, hd⟩
  obtain ⟨ψ, hψ, -, hinv, hle⟩ := isPiece_spec K P F X π hPres sys v w N hw hN j a (hsys.1 a) Dn hp
  let φ : Dn.M →+* stageDatumChart k Dn := Dn.π.codRestrict (stageDatumChart k Dn) (fun m => mem_normE_adjoin_range Dn.π m)
  have hqeq : q = Q.comap φ := by
    ext m
    rw [hqiff m, Ideal.mem_comap]
    constructor
    · rintro ⟨y, hy, hye⟩
      have : φ m = y := Subtype.ext hye.symm
      rw [this]; exact hy
    · intro hm
      exact ⟨φ m, hm, rfl⟩
  have hq : q.IsPrime := hqeq ▸ Ideal.comap_isPrime φ Q
  have hker : RingHom.ker Dn.π ≤ q := by
    intro x hx
    rw [hqiff]
    exact ⟨0, Q.zero_mem, by rw [RingHom.mem_ker.1 hx]; rfl⟩
  have hoff0 := offZ_comap_of_le K hX hYX (sys.chart K a) (stageDatumChart k Dn) hle (hsys.2.1.1 a) Q hQ hoff
  have hiff0 : ∀ m, m ∈ q.comap ψ ↔ (sys.datum a).π m ∈ idealSet (Q.comap (Subalgebra.inclusion hle)) := by
    intro m
    rw [NextSystem.idealSet_comap_inclusion, Ideal.mem_comap, hqiff, hψ]
    exact ⟨fun h => ⟨h, mem_normE_adjoin_range _ m⟩, fun h => h.1⟩
  have hfz0 := hsys.2.2.2.2.2.2.1 a _ (Ideal.comap_isPrime _ _) hoff0 (q.comap ψ) hiff0
  have hker0 : RingHom.ker (sys.datum a).π ≤ q.comap ψ := by
    intro x hx
    apply hker
    rw [RingHom.mem_ker, hψ]
    exact hx
  have hq0 : (q.comap ψ).IsPrime := Ideal.comap_isPrime _ _
  have hlt0 := invariantLexLt_of_finished_of_invariantLexLe hfz0 (hmax.2 a _ hq0 hker0) hfin
  rw [hinv q hq hker hlt0]
  exact hfz0

set_option maxHeartbeats 1600000 in

theorem piece_trivial_off_zeroLocus (Good : CoverGoodness k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (V Y : Model k K) (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K)
    (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K)
    (hctx : StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c) (w N : ℕ) (hw : 1 ≤ w) (hN : 1 ≤ N) (a : sys.ι)
    (c1 : CS.ι) (Dn : StageDatum E (CS.admissibleCover c1) n) (hc1 : sys.pair a = c1) (hp : IsPiece K sys v w N j a Dn)
    (hSt' : letI := algebraOfLe (P.base_le c1); Dn.IsStage (P.polyAction c1) (P.logIdeal c1) (P.generators c1) (CS.chart c1).val.toRingHom) :
    ∀ q : Ideal Dn.M, q.IsPrime → RingHom.ker Dn.π ≤ q →
      (∃ Q0 : Ideal (CS.chart c1), Q0.IsPrime ∧ IsEtaleOverAt (CS.admissibleCover c1) (CS.chart c1) (idealSet Q0) ∧
        letI := algebraOfLe (P.base_le c1);
        ∀ f : MvPolynomial (Fin n) (CS.admissibleCover c1),
          Dn.σ0 f ∈ q ↔ ((MvPolynomial.aeval (P.generators c1) f : CS.chart c1) : E) ∈ idealSet Q0) →
      IsFinishedValue n (Dn.Δ.invariantAt q) := by
  subst hc1
  intro q hq hker hQ0
  obtain ⟨Q0, hQ0, hEt, hiff⟩ := hQ0
  obtain ⟨-, -, -, -, -, hPres, hsys, -, hmax, hfin, -⟩ := hctx
  letI := algebraOfLe (P.base_le (sys.pair a))
  have hSt := hsys.1 a
  have hπσ := hSt.2.2.2.2.2.1
  have hπσ' := hSt'.2.2.2.2.2.1
  obtain ⟨ψ, hψ, -, hinv, -⟩ := isPiece_spec K P F X π hPres sys v w N hw hN j a hSt Dn hp
  have hiff0 : ∀ f : MvPolynomial (Fin n) (CS.admissibleCover (sys.pair a)),
      (sys.datum a).σ0 f ∈ q.comap ψ ↔
        ((MvPolynomial.aeval (P.generators (sys.pair a)) f : CS.chart (sys.pair a)) : E) ∈ idealSet Q0 := by
    intro f
    refine Iff.trans ?_ (hiff f)
    show ψ ((sys.datum a).σ0 f) ∈ q ↔ Dn.σ0 f ∈ q
    have hd : ψ ((sys.datum a).σ0 f) - Dn.σ0 f ∈ q := by
      apply hker
      rw [RingHom.mem_ker, map_sub, hψ, sub_eq_zero]
      exact (RingHom.congr_fun hπσ f).trans (RingHom.congr_fun hπσ' f).symm
    constructor
    · intro h1
      simpa using q.sub_mem h1 hd
    · intro h2
      simpa using q.add_mem hd h2
  have hker0 : RingHom.ker (sys.datum a).π ≤ q.comap ψ := by
    intro x hx
    apply hker
    rw [RingHom.mem_ker, hψ]
    exact hx
  have hq0 : (q.comap ψ).IsPrime := Ideal.comap_isPrime _ _
  have hfin0 := hsys.2.2.2.2.2.2.2.1 a (q.comap ψ) hq0 hker0 ⟨Q0, hQ0, hEt, hiff0⟩
  have hlt0 := invariantLexLt_of_finished_of_invariantLexLe hfin0 (hmax.2 a _ hq0 hker0) hfin
  rw [hinv q hq hker hlt0]
  exact hfin0

theorem drop_and_offZ_clauses_of_pieces (Good : CoverGoodness k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (V Y : Model k K) (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K)
    (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K)
    (hctx : StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c) (w N : ℕ) (hw : 1 ≤ w) (hN : 1 ≤ N)
    (sys' : StageSystem K CS n) (hP : ∀ a', ∃ a, sys.pair a = sys'.pair a' ∧ IsPiece K sys v w N j a (sys'.datum a'))
    (hA : MembersAreStages K P sys') :
    OffZPrimesFinished K X π sys' ∧ EtalePointsFinished K P sys' ∧ sys'.AllValuesLt K v := by
  refine ⟨?_, ?_, ?_⟩
  · intro a' Q hQ hoff q hq
    obtain ⟨a, -, hpa⟩ := hP a'
    exact piece_finished_offZ K Good F X π V Y CS P Yi sys v j e N' c hctx w N hw hN a (sys'.datum a') hpa Q hQ hoff q hq
  · intro a' q hq hker hQ0
    obtain ⟨a, ha, hpa⟩ := hP a'
    exact piece_trivial_off_zeroLocus K Good F X π V Y CS P Yi sys v j e N' c hctx w N hw hN a (sys'.pair a') (sys'.datum a') ha hpa
      (hA a') q hq hker hQ0
  · intro a' q hq hker
    obtain ⟨a, -, hpa⟩ := hP a'
    exact invariant_drops_on_piece K Good F X π V Y CS P Yi sys v j e N' c hctx w N hw hN a (sys'.datum a') hpa q hq hker

end Foliation.AllRanks.Global.Stages.NextSystem

end
