import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound.LeastExponents
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.LinksToPrincipalization
import Desingularization.SemistableReduction.LogChartAlgebra.BoundaryComponentValuation
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

def ControlledAfterStages (X0 : _root_.Desingularization.LogRegularModels.Model k K) (π0 II0 : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ) {N : ℕ} {m : Fin N → ℕ}
    (J : (α : Fin N) → Fin (m α) → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (β : ℕ) (X : _root_.Desingularization.LogRegularModels.Model k K) (D I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ControlledByBase X0 π0 II0 ρ₀ X D I ∧ ∀ α : Fin N, α.val < β → ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X0 (sumIdeal (J α))) R

theorem controlledAfterStages_congr {X0 : _root_.Desingularization.LogRegularModels.Model k K} {π0 II0 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} {N : ℕ} {m : Fin N → ℕ}
    {J : (α : Fin N) → Fin (m α) → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {β : ℕ} {X : _root_.Desingularization.LogRegularModels.Model k K} {D I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (h : ∀ R ∈ X, I R = I' R) (hv : ControlledAfterStages X0 π0 II0 ρ₀ J β X D I) : ControlledAfterStages X0 π0 II0 ρ₀ J β X D I' := by
  exact ⟨controlledByBase_congr h hv.1, hv.2⟩

private theorem stages_spanIn_spanIn {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R S) =
      _root_.Desingularization.LogRegularModels.spanIn R' S := by
  have := span_iUnion_span_of_le h (fun _ : Unit => S)
  rw [Set.iUnion_const, Set.iUnion_const] at this
  exact this

theorem principal_of_dominates {X0 : _root_.Desingularization.LogRegularModels.Model k K} (hX0 : _root_.Desingularization.LogRegularModels.IsNormalVariety X0) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R0 R' R'' : Subalgebra k K}
    (hR0 : R0 ∈ X0) (hl' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hl'' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R'') (d1 : _root_.Desingularization.LogRegularModels.Dominates R' R0)
    (d2 : _root_.Desingularization.LogRegularModels.Dominates R'' R') (hp : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X0 J) R') : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X0 J) R'' := by
  obtain ⟨g, hg⟩ := hp
  have d3 := TowerComposition.dominates_trans d2 d1
  have e1 : _root_.Desingularization.LogRegularModels.pullback X0 J R' = _root_.Desingularization.LogRegularModels.spanIn R' (J R0) :=
    SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hX0 hl' hR0 d1
  have e2 : _root_.Desingularization.LogRegularModels.pullback X0 J R'' = _root_.Desingularization.LogRegularModels.spanIn R'' (J R0) :=
    SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hX0 hl'' hR0 d3
  unfold Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt
  refine ⟨g, ?_⟩
  rw [e2, ← stages_spanIn_spanIn d2.1 (J R0), ← e1, hg, stages_spanIn_spanIn d2.1]

theorem pullback_sum_pullback_eq {X0 X : _root_.Desingularization.LogRegularModels.Model k K} (hX0 : _root_.Desingularization.LogRegularModels.IsNormalVariety X0) (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {m : ℕ} (J : Fin m → _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    {R0 R R'' : Subalgebra k K} (hR0 : R0 ∈ X0) (hR : R ∈ X) (hlR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R'')
    (d1 : _root_.Desingularization.LogRegularModels.Dominates R R0) (d2 : _root_.Desingularization.LogRegularModels.Dominates R'' R) :
    _root_.Desingularization.LogRegularModels.pullback X (sumIdeal fun t => _root_.Desingularization.LogRegularModels.pullback X0 (J t)) R'' = _root_.Desingularization.LogRegularModels.pullback X0 (sumIdeal J) R'' := by
  have d3 := TowerComposition.dominates_trans d2 d1
  have e : ∀ t, _root_.Desingularization.LogRegularModels.pullback X0 (J t) R = _root_.Desingularization.LogRegularModels.spanIn R (J t R0) :=
    fun t => SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hX0 hlR hR0 d1
  have eL : _root_.Desingularization.LogRegularModels.pullback X (sumIdeal fun t => _root_.Desingularization.LogRegularModels.pullback X0 (J t)) R'' =
      _root_.Desingularization.LogRegularModels.spanIn R'' (sumIdeal (fun t => _root_.Desingularization.LogRegularModels.pullback X0 (J t)) R) :=
    SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hX hl hR d2
  have eR : _root_.Desingularization.LogRegularModels.pullback X0 (sumIdeal J) R'' = _root_.Desingularization.LogRegularModels.spanIn R'' (sumIdeal J R0) :=
    SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hX0 hl hR0 d3
  rw [eL, eR]
  unfold sumIdeal
  rw [stages_spanIn_spanIn d2.1, stages_spanIn_spanIn d3.1]
  simp only [e]
  exact span_iUnion_span_of_le d2.1 (fun t => J t R0)

theorem monomial_mem_of_le {π0 D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R0 R : Subalgebra k K} (hle : R0 ≤ R) (hD : D R ⊆ _root_.Desingularization.LogRegularModels.spanIn R (π0 R0))
    {m : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π0 R0) : m ∈ _root_.Desingularization.LogRegularModels.monomials D R := by
  simp only [_root_.Desingularization.LogRegularModels.monomials, Set.mem_ofPred_eq] at hm ⊢
  obtain ⟨hm0, hmne, hrad⟩ := hm
  have hmR : m ∈ R := hle hm0
  let I : Ideal R := Ideal.span {(⟨m, hmR⟩ : R)}
  let Nm : Submodule R K := Submodule.map (Algebra.linearMap R K) I.radical
  have key : π0 R0 ⊆ (Nm : Set K) := by
    intro y hy
    obtain ⟨hy0, n, hn⟩ := hrad hy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
    refine Submodule.mem_map.2 ⟨⟨y, hle hy0⟩, Ideal.mem_radical_of_pow_mem (m := n) (Ideal.le_radical ?_), rfl⟩
    refine Ideal.mem_span_singleton'.2 ⟨(⟨c, hle c.2⟩ : R), ?_⟩
    apply Subtype.ext
    simpa [Subalgebra.smul_def] using hc
  refine ⟨hmR, hmne, fun x hx => ?_⟩
  have hxN : x ∈ Nm := Submodule.span_le.2 key (hD hx)
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hxN
  obtain ⟨n, hn⟩ := ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨a.2, n, Submodule.mem_span_singleton.2 ⟨c, ?_⟩⟩
  have hc' := congrArg Subtype.val hc
  simpa [Subalgebra.smul_def] using hc'

theorem principalMonomialFamily_pullback {X0 X : _root_.Desingularization.LogRegularModels.Model k K} {π0 D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX0 : _root_.Desingularization.LogRegularModels.IsNormalVariety X0) (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (hov : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver X X0) (hsub : ∀ R ∈ X, D R ⊆ _root_.Desingularization.LogRegularModels.pullback X0 π0 R) {m : ℕ} {J : Fin m → _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : PrincipalMonomialFamily X0 π0 J) :
    (∀ t, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (_root_.Desingularization.LogRegularModels.pullback X0 (J t))) ∧ ∀ t, ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X0 (J t)) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal D (_root_.Desingularization.LogRegularModels.pullback X0 (J t)) R := by
  refine ⟨fun t => SemistableReduction.BirationalAlgebra.ToricResolution.ImageLattices.isIdealSheaf_pullback
      (SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k) hX0 hX hov (hJ t).1, fun t R hR => ?_⟩
  obtain ⟨R0, hR0, d⟩ := hov R hR
  have hl := TowerComposition.isLocal_of_mem hX hR
  have heq : _root_.Desingularization.LogRegularModels.pullback X0 (J t) R = _root_.Desingularization.LogRegularModels.spanIn R (J t R0) :=
    SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hX0 hl hR0 d
  have hDR : D R ⊆ _root_.Desingularization.LogRegularModels.spanIn R (π0 R0) := by
    have e0 : _root_.Desingularization.LogRegularModels.pullback X0 π0 R = _root_.Desingularization.LogRegularModels.spanIn R (π0 R0) :=
      SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hX0 hl hR0 d
    rw [← e0]
    exact hsub R hR
  obtain ⟨hpr, hmon⟩ := (hJ t).2 R0 hR0
  have hmon' : J t R0 = _root_.Desingularization.LogRegularModels.spanIn R0 (J t R0 ∩ _root_.Desingularization.LogRegularModels.monomials π0 R0) := hmon
  refine And.intro ?_ ?_
  · obtain ⟨g, hg⟩ := hpr
    unfold Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt
    refine ⟨g, ?_⟩
    rw [heq, hg, stages_spanIn_spanIn d.1]
  · show _root_.Desingularization.LogRegularModels.pullback X0 (J t) R =
      _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.pullback X0 (J t) R ∩ _root_.Desingularization.LogRegularModels.monomials D R)
    apply Set.Subset.antisymm
    · have h1 : _root_.Desingularization.LogRegularModels.pullback X0 (J t) R =
          _root_.Desingularization.LogRegularModels.spanIn R (J t R0 ∩ _root_.Desingularization.LogRegularModels.monomials π0 R0) :=
        heq.trans ((congrArg (_root_.Desingularization.LogRegularModels.spanIn R) hmon').trans (stages_spanIn_spanIn d.1 _))
      refine (Eq.subset h1).trans (span_mono ?_)
      intro y hy
      refine ⟨?_, monomial_mem_of_le d.1 hDR hy.2⟩
      rw [heq]
      exact subset_span _ hy.1
    · have h2 := span_subset_span_of_subset_span (R := R)
        (A := _root_.Desingularization.LogRegularModels.pullback X0 (J t) R ∩ _root_.Desingularization.LogRegularModels.monomials D R)
        (B := J t R0) (fun y hy => heq ▸ hy.1)
      rw [← heq] at h2
      exact h2

theorem controlledAfterStages_succ_tower (hM : MonomialSum k) (hP : PermissibleBlowup k) (hL : LogMonomialPersists k) (hN : ResidualSpansUnderBlowup k) {X0 : _root_.Desingularization.LogRegularModels.Model k K}
    {π0 II0 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (hX0 : _root_.Desingularization.LogRegularModels.IsNormalVariety X0) {N : ℕ} {m : Fin N → ℕ}
    {J : (α : Fin N) → Fin (m α) → _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : ∀ α, PrincipalMonomialFamily X0 π0 (J α)) (β : Fin N) {X : _root_.Desingularization.LogRegularModels.Model k K}
    {D I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hv : ControlledAfterStages X0 π0 II0 ρ₀ J β.val X D I) :
    ∃ T : BlowupTower X D, T.CentersOffIdeal I ∧ T.Coordinates I ∧ T.Coordinates' I ∧
      ControlledAfterStages X0 π0 II0 ρ₀ J (β.val + 1) T.last T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X I) := by
  obtain ⟨hcb, hst⟩ := hv
  obtain ⟨hRI, hov, hsub, -⟩ := id hcb
  obtain ⟨hsnc, hIc, hLM, -, -⟩ := id hRI
  have hXn : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hsnc.1
  have hF := principalMonomialFamily_pullback hX0 hXn hov hsub (hJ β)
  obtain ⟨T, hA, hO, hT⟩ := hM K X D (m β) (fun t => _root_.Desingularization.LogRegularModels.pullback X0 (J β t)) hsnc hF.1 hF.2
  have hCoord : T.Coordinates I := TowerComposition.coordinated_of_alpha T hA
  have hsteps := TowerComposition.tower_steps_snc_over_logMonomial hP hL T hsnc hIc hLM hCoord
  have halong := controlledByBase_along_tower hN hX0 hcb T hA hO
  refine ⟨T, TowerComposition.tower_offIdeal_of_centres_off T hsnc hIc (fun i => (hsteps i).1) hO, hCoord,
    TowerComposition.coordinated_of_alpha' T hA, ?_⟩
  refine And.intro (halong (Fin.last _)).1 ?_
  intro α hα R'' hR''
  have hlastsnc := (hsteps (Fin.last _)).1
  have hl'' := TowerComposition.isLocal_of_mem hlastsnc.1 hR''
  obtain ⟨R', hR', d2⟩ := (halong (Fin.last _)).2 R'' hR''
  obtain ⟨R0, hR0, d1⟩ := hov R' hR'
  have hl' := TowerComposition.isLocal_of_mem hXn hR'
  rcases Nat.lt_succ_iff_lt_or_eq.1 hα with h | h
  · exact principal_of_dominates hX0 hR0 hl' hl'' d1 d2 (hst α h R' hR')
  · have hαβ : α = β := Fin.ext h
    subst hαβ
    have e := pullback_sum_pullback_eq hX0 hXn (J α) hR0 hR' hl' hl'' d1 d2
    obtain ⟨g, hg⟩ := (hT R'' hR'').1
    unfold Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt
    exact ⟨g, e.symm.trans hg⟩

theorem controlledAfterStages_succ_reachable (hM : MonomialSum k) (hP : PermissibleBlowup k) (hL : LogMonomialPersists k) (hN : ResidualSpansUnderBlowup k) {X0 : _root_.Desingularization.LogRegularModels.Model k K}
    {π0 II0 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (hX0 : _root_.Desingularization.LogRegularModels.IsNormalVariety X0) {N : ℕ} {m : Fin N → ℕ}
    {J : (α : Fin N) → Fin (m α) → _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : ∀ α, PrincipalMonomialFamily X0 π0 (J α)) (β : Fin N) {X : _root_.Desingularization.LogRegularModels.Model k K}
    {D I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hv : ControlledAfterStages X0 π0 II0 ρ₀ J β.val X D I) : ReachableByTower X D I (ControlledAfterStages X0 π0 II0 ρ₀ J (β.val + 1)) := by
  obtain ⟨T, h1, -, h3, h4⟩ := controlledAfterStages_succ_tower hM hP hL hN hX0 hJ β hv
  unfold ReachableByTower
  exact ⟨T, h1, h3, h4⟩

theorem reachable_after_all_stages (hM : MonomialSum k) (hP : PermissibleBlowup k) (hL : LogMonomialPersists k) (hT : TowerConcatenation k) (hNI : ResidualExponentsIntrinsic k)
    (hN : ResidualSpansUnderBlowup k) {X0 : _root_.Desingularization.LogRegularModels.Model k K} {π0 II0 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (hin : RoundInput X0 π0 II0 ρ₀) {N : ℕ}
    {m : Fin N → ℕ} {J : (α : Fin N) → Fin (m α) → _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : ∀ α, PrincipalMonomialFamily X0 π0 (J α)) :
    ∀ β ≤ N, ReachableByTower X0 π0 II0 (ControlledAfterStages X0 π0 II0 ρ₀ J β) := by
  have hsnc : SncSpace X0 π0 := hin.1
  have hX0 : _root_.Desingularization.LogRegularModels.IsNormalVariety X0 := hsnc.1
  intro β
  induction β with
  | zero =>
    intro _
    refine reachableByTower_of_self (fun I' h hq => controlledAfterStages_congr h hq) hX0 hin.2.1 ?_
    refine And.intro (controlledByBase_self hNI hin) ?_
    intro α hα
    exact absurd hα (Nat.not_lt_zero _)
  | succ b ih =>
    intro hb
    have hb' : b < N := hb
    refine reachableByTower_trans hT (fun X D I I' h hq => controlledAfterStages_congr h hq) hsnc (ih hb'.le) ?_
    intro X' D' I' hq
    exact controlledAfterStages_succ_reachable hM hP hL hN hX0 hJ ⟨b, hb'⟩ hq

theorem controlledAfterStages_of_input {X0 : _root_.Desingularization.LogRegularModels.Model k K} {π0 II0 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (hin0 : RoundInput X0 π0 II0 ρ₀)
    (hne : ResidualExponentsNonempty X0 π0 II0 ρ₀) {N : ℕ} {m : Fin N → ℕ} {J : (α : Fin N) → Fin (m α) → _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hgl : ∀ R ∈ X0, InNonMonomialLocus π0 II0 ρ₀ R → ∃ α, ∀ P : LogMonomialPresentation π0 II0 R,
      _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' residualExponents P) = sumIdeal (J α) R)
    {X : _root_.Desingularization.LogRegularModels.Model k K} {D I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hv : ControlledAfterStages X0 π0 II0 ρ₀ J N X D I) : ResidualPrincipalInput X D I ρ₀ := by
  obtain ⟨hcb, hst⟩ := hv
  obtain ⟨hRI, -, -, hnm⟩ := hcb
  have hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hRI.1.1
  have hX0 : _root_.Desingularization.LogRegularModels.IsNormalVariety X0 := hin0.1.1
  have hLM0 : ∀ R ∈ X0, Nonempty (LogMonomialPresentation π0 II0 R) := hin0.2.2.1
  have hneR : ResidualExponentsNonempty X D I ρ₀ := by
    intro R hR hNM P
    obtain ⟨R0, hR0, -, hNM0, hag⟩ := hnm R hR hNM
    obtain ⟨P0⟩ := hLM0 R0 hR0
    obtain ⟨b, hb⟩ := hne R0 hR0 hNM0 P0
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have e := hag P P0
    rw [hemp, Set.image_empty] at e
    have hmem : monomial P0.coordinates b ∈
        _root_.Desingularization.LogRegularModels.spanIn R (monomial P0.coordinates '' residualExponents P0) :=
      subset_span _ ⟨b, hb, rfl⟩
    rw [← e] at hmem
    have h0 : monomial P0.coordinates b = 0 := by
      simpa [_root_.Desingularization.LogRegularModels.spanIn] using hmem
    rw [monomial_eq_prod_units] at h0
    exact Units.ne_zero _ h0
  refine ⟨hRI, hneR, ?_⟩
  intro R hR hNM P
  obtain ⟨R0, hR0, d, hNM0, hag⟩ := hnm R hR hNM
  obtain ⟨P0⟩ := hLM0 R0 hR0
  obtain ⟨α, hα⟩ := hgl R0 hR0 hNM0
  have hl := TowerComposition.isLocal_of_mem hX hR
  obtain ⟨g, hg⟩ := hst α α.isLt R hR
  have facts := MonomialIdealPairs.birational_algebra_facts k
  have e2 : _root_.Desingularization.LogRegularModels.pullback X0 (sumIdeal (J α)) R =
      _root_.Desingularization.LogRegularModels.spanIn R (sumIdeal (J α) R0) :=
    SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates hX0 hl hR0 d
  refine exists_least_exponent_of_principal facts.subalgebra_spectrum facts.snc_log_coordinates hl
    (MonomialIdealPairs.isEssentiallyFiniteType_of_mem facts.normal_variety hX hR) P.coordinates P.snc _
    (hneR R hR hNM P) g ?_
  rw [hag P P0, ← stages_spanIn_spanIn d.1 (monomial P0.coordinates '' residualExponents P0), hα P0, ← e2]
  exact hg

theorem roundMakingResidualPrincipal_of_steps (hM : MonomialSum k) (hP : PermissibleBlowup k) (hL : LogMonomialPersists k) (hT : TowerConcatenation k) (hNI : ResidualExponentsIntrinsic k)
    (hG : ResidualSpansGloballyMonomial k) (hN : ResidualSpansUnderBlowup k) : RoundMakingResidualPrincipal k := by
  unfold RoundMakingResidualPrincipal
  intro K _ _ X π II ρ₀ hin hne
  obtain ⟨N, m, J, hJ, hgl⟩ := hG K X π II ρ₀ hin
  obtain ⟨T, h1, h2, h3⟩ := reachable_after_all_stages hM hP hL hT hNI hN hin hJ N le_rfl
  unfold ReachableByTower
  exact ⟨T, h1, h2, controlledAfterStages_of_input hin hne hgl h3⟩

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound
