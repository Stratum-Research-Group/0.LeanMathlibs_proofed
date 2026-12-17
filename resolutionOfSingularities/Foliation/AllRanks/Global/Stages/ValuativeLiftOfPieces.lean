import Foliation.AllRanks.Global.Stages.DerivationLiftOfPieces
import Foliation.AllRanks.Global.Stages.ValuativeLiftAlongStep
import Foliation.AllRanks.Global.Stages.NormalizationRootChartBasics
import Foliation.AllRanks.Global.Stages.NormalizationInside
import Foliation.AllRanks.Global.Stages.TangentChartCombinationInputs
import Foliation.AllRanks.Global.Stages.DerivationLiftInitialStage

noncomputable section

namespace Foliation.AllRanks.Global.Stages.DerivationLift

open Desingularization.LogRegularModels Compat.Torification Resolution Polynomial

universe u

set_option maxHeartbeats 2000000

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem liftsWithCoefficientsIn_piece [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (K : IntermediateField k E)
    {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n)
    (v : List ℚ) (w N : ℕ) (j : Subalgebra k E → Set E) (a : sys.ι) {A' : Type u} [CommRing A']
    (Dn : StageDatum E A' n) (hpc : IsPiece K sys v w N j a Dn) (hwN : 1 ≤ w * N)
    (hDat : (sys.datum a).Δ.IsLieDatum) (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ))
    (hdiv : Statement.CompleteModels.IsDivisorial k μ) (θ : Derivation k E E) (hθ : θ ∈ InvariantIdeals.valuationLogDerivations K' μ)
    (hDnO : ∀ m, Dn.π m ∈ InvariantIdeals.valuationRingIn K' μ)
    (hold : LiftsWithCoefficientsIn (sys.datum a).Δ (sys.datum a).π θ (InvariantIdeals.valuationRingIn K' μ)) : LiftsWithCoefficientsIn Dn.Δ Dn.π θ (InvariantIdeals.valuationRingIn K' μ) := by
  obtain ⟨ph, t, h, hh, Dh, hC, hk⟩ := hpc
  have hlift : ∀ f, localizedHom (sys.datum a) h hh (algebraMap (sys.datum a).M (Localization.Away h) f) = (sys.datum a).π f :=
    fun f => IsLocalization.lift_eq _ _
  have hloc : LiftsWithCoefficientsIn (localizedDatum (sys.datum a) h Dh) (localizedHom (sys.datum a) h hh) θ (InvariantIdeals.valuationRingIn K' μ) :=
    liftsWithCoefficientsIn_baseChange (sys.datum a).Δ (algebraMap (sys.datum a).M (Localization.Away h)) Dh hC (sys.datum a).π
      (localizedHom (sys.datum a) h hh) hlift (derivationAlongUnique_away h _ (by rw [hlift]; exact hh)) θ _ hold
  rcases hk with hk1 | hk2
  · obtain ⟨ci, -, hHyp, -, -, hph0, Dt, D1, π1, hExt, hCD, hπ1, hπ1s, ht, ⟨ε, hr, hD, -, hπε⟩, -⟩ := hk1
    have hs : π1 ci.radicalInChart ≠ 0 := by
      rw [hπ1s]; rintro rfl
      rw [zero_pow (by omega)] at ht
      exact hph0 ht.symm
    have hπ1O : ∀ m, π1 m ∈ InvariantIdeals.valuationRingIn K' μ := fun m => by rw [← hπε]; exact hDnO _
    exact liftsWithCoefficientsIn_ringEquiv ε D1 Dn.Δ hr hD π1 Dn.π hπε θ _
      (liftsWithCoefficientsIn_kummerChart K' μ hdiv θ hθ (localizedDatum (sys.datum a) h Dh) rfl ci v hHyp Dt hExt D1 hCD (localizedHom (sys.datum a) h hh) π1 hπ1
        hs hπ1O hloc)
  · obtain ⟨-, -, -, D1, π1, hC1, hπ1, hπs, ⟨ε, hr, hD, -, hπε⟩, -⟩ := hk2
    have hE : ((w * N : ℕ) : E) ≠ 0 := natCast_ne_zero_of_datum hDat (sys.datum a).π (by omega)
    have hb := liftsWithCoefficientsIn_baseChange (localizedDatum (sys.datum a) h Dh)
      (algebraMap (Localization.Away h) (RootAdjoinedRing (w * N) (1 : Localization.Away h))) D1 hC1
      (localizedHom (sys.datum a) h hh) π1 hπ1
      (derivationAlongUnique_adjoinRoot (w * N) hwN (1 : Localization.Away h) π1 hE (by
        show π1 (adjoinedRoot (w * N) (1 : Localization.Away h)) ≠ 0
        rw [hπs]; exact one_ne_zero)) θ _ hloc
    exact liftsWithCoefficientsIn_ringEquiv (Δ1 := (localizedDatum (sys.datum a) h Dh).baseChange
      (algebraMap (Localization.Away h) (RootAdjoinedRing (w * N) (1 : Localization.Away h))) D1) ε Dn.Δ hr hD π1 Dn.π hπε θ _ hb

theorem range_subset_range_piece (K : IntermediateField k E) {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n)
    (v : List ℚ) (w N : ℕ) (j : Subalgebra k E → Set E) (a : sys.ι) {A' : Type u} [CommRing A']
    (Dn : StageDatum E A' n) (hpc : IsPiece K sys v w N j a Dn) :
    ∀ f, ∃ m, Dn.π m = (sys.datum a).π f := by
  obtain ⟨ph, t, h, hh, Dh, hC, hk⟩ := hpc
  have hlift : ∀ f, localizedHom (sys.datum a) h hh (algebraMap (sys.datum a).M (Localization.Away h) f) = (sys.datum a).π f :=
    fun f => IsLocalization.lift_eq _ _
  intro f
  rcases hk with hk1 | hk2
  · obtain ⟨ci, -, -, -, -, -, Dt, D1, π1, -, -, hπ1, -, -, ⟨ε, hr, -, -, hπε⟩, -⟩ := hk1
    exact ⟨ε (algebraMap _ ci.chartRing (algebraMap (sys.datum a).M (Localization.Away h) f)), by rw [hπε, hπ1, hlift]⟩
  · obtain ⟨-, -, -, D1, π1, -, hπ1, -, ⟨ε, hr, -, -, hπε⟩, -⟩ := hk2
    exact ⟨ε (algebraMap _ _ (algebraMap (sys.datum a).M (Localization.Away h) f)), by rw [hπε, hπ1, hlift]⟩

theorem base_le_fracE_stageChart (Good : CoverGoodness k E) (K : IntermediateField k E) {CS : ChartSystem k E K} {ρ n : ℕ}
    (P : PresentationSystem K CS ρ n) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y Yi : Model k K)
    (hcov : IsCoveredPair K Good F X π V Y CS) (sys : StageSystem K CS n) (hsys : sys.IsStageSystem K P F X π Yi) (a : sys.ι) :
    K ≤ InvariantIdeals.fractionFieldIn (sys.chart K a) := by
  obtain ⟨-, -, -, -, -, -, -, -, hcs, -⟩ := id hcov
  obtain ⟨hbase, -, hadm, -, -, -, -, -⟩ := hcs (sys.pair a)
  refine (le_fracE_of_toE_chart_le K (CS.base (sys.pair a)) hbase (CS.admissibleCover (sys.pair a)) hadm.1).trans
    (InvariantIdeals.fractionFieldIn_le_of_le ?_)
  intro x hx
  have hst := (hsys.1 a).2.2.2.2.2.1
  have h1 := congrArg (fun g => g (MvPolynomial.C (⟨x, hx⟩ : CS.admissibleCover (sys.pair a)))) hst
  simp only [RingHom.comp_apply] at h1
  apply self_le_normE
  apply Algebra.subset_adjoin
  refine ⟨_, h1.trans ?_⟩
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
  rfl

theorem valuativeLiftClause_of_pieces [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (Good : CoverGoodness k E)
    (K : IntermediateField k E) (hKE : Algebra.IsAlgebraic K E) {CS : ChartSystem k E K} {ρ n : ℕ}
    (P : PresentationSystem K CS ρ n) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y Yi : Model k K)
    (hcov : IsCoveredPair K Good F X π V Y CS) (sys sys' : StageSystem K CS n)
    (v : List ℚ) (w N : ℕ) (j : Subalgebra k E → Set E) (hsys : sys.IsStageSystem K P F X π Yi) (hwN : 1 ≤ w * N)
    (hpc : ∀ a', ∃ a, sys.pair a = sys'.pair a' ∧ IsPiece K sys v w N j a (sys'.datum a')) :
    ValuativeDerivationsGenerated K F X π sys' := by
  classical
  intro a' K' s _hs hK' μ hμ θ hθ
  obtain ⟨a, -, hp⟩ := hpc a'
  have hCC' : sys.chart K a ≤ sys'.chart K a' := by
    refine normE_mono (Algebra.adjoin_le ?_)
    rintro _ ⟨f, rfl⟩
    obtain ⟨m, hm⟩ := range_subset_range_piece K sys v w N j a (sys'.datum a') hp f
    exact Algebra.subset_adjoin ⟨m, hm⟩
  have hfr' : InvariantIdeals.fractionFieldIn (sys'.chart K a') ≤ K' := by
    rw [hK']; intro x hx; exact IntermediateField.subset_adjoin k _ (Or.inl hx)
  have hfr : InvariantIdeals.fractionFieldIn (sys.chart K a) ≤ K' := (InvariantIdeals.fractionFieldIn_le_of_le hCC').trans hfr'
  obtain ⟨A'', ⟨t'', ht''⟩, -, hfr'', -⟩ := hμ.1.2.2
  let s0 : Finset E := t''.map (Function.Embedding.subtype _)
  have hs0K : ∀ x ∈ (s0 : Set E), x ∈ K' := by
    intro x hx
    simp only [s0, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨y, -, rfl⟩ := hx; exact y.2
  have hK'0 : K' = IntermediateField.adjoin k ((InvariantIdeals.fractionFieldIn (sys.chart K a) : Set E) ∪ (s0 : Set E)) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨p, hp', q, hq, -, hpq⟩ := hfr'' ⟨x, hx⟩
      have hA : ∀ z ∈ A'', (z : E) ∈ IntermediateField.adjoin k ((InvariantIdeals.fractionFieldIn (sys.chart K a) : Set E) ∪ (s0 : Set E)) := by
        intro z hz
        rw [← ht''] at hz
        induction hz using Algebra.adjoin_induction with
        | mem z hz =>
          apply IntermediateField.subset_adjoin
          right
          simp only [s0, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe]
          exact ⟨z, hz, rfl⟩
        | algebraMap r => exact IntermediateField.algebraMap_mem _ r
        | add z1 z2 _ _ h1 h2 => exact IntermediateField.add_mem _ h1 h2
        | mul z1 z2 _ _ h1 h2 => exact IntermediateField.mul_mem _ h1 h2
      have hx' : x = (p : E) / (q : E) := by
        have := congrArg Subtype.val hpq
        simpa using this
      rw [hx']
      exact IntermediateField.div_mem _ (hA p hp') (hA q hq)
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · exact hfr hx
      · exact hs0K x hx
  have hKch := base_le_fracE_stageChart Good K P F X π V Y Yi hcov sys hsys a
  have hs0 : ∀ x ∈ s0, IsAlgebraic (InvariantIdeals.fractionFieldIn (sys.chart K a)) x := fun x _ =>
    (InvariantIdeals.isIntegral_of_isAlgebraic_of_le K (InvariantIdeals.fractionFieldIn (sys.chart K a)) hKE hKch x).isAlgebraic
  have hcent : InvariantIdeals.IsDivisorialCenteredOver K' (sys.chart K a) (idealOnChart K X π (sys.chart K a)) μ :=
    ⟨hμ.1, fun x hx => hμ.2.1 x (hCC' hx), fun x hx => hμ.2.2 x (idealOnChart_subset_of_le' K X π hCC' hx)⟩
  obtain ⟨L, Yl, cl, hclO, hcl⟩ := hsys.2.2.2.2.2.2.2.2.2 a K' s0 hs0 hK'0 μ hcent θ hθ
  have hπC : ∀ m, (sys.datum a).π m ∈ sys.chart K a := fun m => self_le_normE _ (Algebra.subset_adjoin ⟨m, rfl⟩)
  have hold : LiftsWithCoefficientsIn (sys.datum a).Δ (sys.datum a).π θ (InvariantIdeals.valuationRingIn K' μ) := by
    refine ⟨fun jj => ∑ l, cl l * (sys.datum a).π (Yl l jj), fun jj => ?_, fun f => ?_⟩
    · exact sum_mem_valuationRingIn K' μ _ _ fun l _ => DerivationLift.mul_mem_valuationRingIn K' μ (hclO l) (hμ.2.1 _ (hCC' (hπC _)))
    · rw [hcl f]
      simp only [DerivationDatum.action, _root_.map_sum, _root_.map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun jj _ => by ring
  have hπC' : ∀ m, (sys'.datum a').π m ∈ sys'.chart K a' := fun m => self_le_normE _ (Algebra.subset_adjoin ⟨m, rfl⟩)
  obtain ⟨η, hηO, hη⟩ := liftsWithCoefficientsIn_piece K sys v w N j a (sys'.datum a') hp hwN (hsys.1 a).1 K' μ hμ.1 θ hθ.2
    (fun m => hμ.2.1 _ (hπC' m)) hold
  refine ⟨(sys'.datum a').Δ.rank, fun l => Pi.single l 1, η, hηO, fun m => ?_⟩
  rw [← hη m]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 2
  simp [DerivationDatum.action, Pi.single_apply]

end Foliation.AllRanks.Global.Stages.DerivationLift

end
