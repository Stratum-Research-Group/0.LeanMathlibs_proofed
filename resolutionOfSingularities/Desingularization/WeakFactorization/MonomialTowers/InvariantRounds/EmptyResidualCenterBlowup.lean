import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.PermissibleEmptyResidualCenter
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.MonomialHullPresentation
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.SemistableReduction.BirationalAlgebra Classical

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

theorem mul_mem_span_of_forall {R : Subalgebra k K} {T U : Set K} (g : K) (hT : ∀ x ∈ T, g * x ∈ _root_.Desingularization.LogRegularModels.spanIn R U) :
    ∀ z ∈ _root_.Desingularization.LogRegularModels.spanIn R T, g * z ∈ _root_.Desingularization.LogRegularModels.spanIn R U := by
  have key : ∀ z ∈ Submodule.span R T, g * z ∈ Submodule.span R U := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact hT x hx
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  intro z hz
  exact key z hz

theorem generator_mem_monomials {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) {R : Subalgebra k K}
    (hR : R ∈ X) (P : LogMonomialPresentation π II R) {g : K} (hg : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {g}) : g ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  have hEq := TowerComposition.monomialHull_eq_span_presentation K X π II R P hX hR
  obtain ⟨a, ha⟩ := P.nondegenerate
  have hma : monomial P.coordinates a ∈ monomialHull π II R := by
    rw [hEq]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  rw [hg] at hma
  have hgmem : g ∈ monomialHull π II R := by
    rw [hg]
    exact Submodule.subset_span (Set.mem_singleton g)
  refine ⟨monomialHull_subset hX hII hR hgmem, ?_, ?_⟩
  · intro h0
    subst h0
    have : monomial P.coordinates a ∈ (Submodule.span R ({0} : Set K) : Set K) := hma
    rw [Submodule.span_singleton_eq_bot.mpr rfl] at this
    exact monomial_ne_zero_of_logCoord P.coordinates a this
  · intro b hb
    have hm := TowerComposition.logMonomial_mem_monomials hX hR P.coordinates P.snc a
    obtain ⟨hbR, n, hn⟩ := hm.2.2 hb
    refine ⟨hbR, n, ?_⟩
    have hsub : _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates a} ⊆ _root_.Desingularization.LogRegularModels.spanIn R {g} :=
      span_subset_of_subset_span (Set.singleton_subset_iff.mpr hma)
    exact hsub hn

private theorem mem_spanIn_singleton_iff_mem_ideal {R' : Subalgebra k K} {m : K} (hm : m ∈ R') (x : R') :
    (x : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R' {m} ↔ x ∈ Ideal.span {(⟨m, hm⟩ : R')} := by
  show (x : K) ∈ Submodule.span R' {m} ↔ _
  rw [Submodule.mem_span_singleton, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, Subtype.ext ?_⟩
    rw [← hr, Subalgebra.smul_def, smul_eq_mul]
    rfl
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [← hr, Subalgebra.smul_def, smul_eq_mul]
    rfl

private theorem mem_radical_iff_mem_ideal_radical {R' : Subalgebra k K} {m : K} (hm : m ∈ R') (x : R') :
    (x : K) ∈ _root_.Desingularization.LogRegularModels.radical R' {m} ↔ x ∈ (Ideal.span {(⟨m, hm⟩ : R')}).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, (mem_spanIn_singleton_iff_mem_ideal hm (x ^ n)).mp ?_⟩
    simpa using hn
  · rintro ⟨n, hn⟩
    refine ⟨x.2, n, ?_⟩
    have := (mem_spanIn_singleton_iff_mem_ideal hm (x ^ n)).mpr hn
    simpa using this

private theorem spanIn_subset_radical_singleton {R' : Subalgebra k K} {m : K} (hm : m ∈ R') {S : Set K}
    (hS : S ⊆ _root_.Desingularization.LogRegularModels.radical R' {m}) :
    _root_.Desingularization.LogRegularModels.spanIn R' S ⊆ _root_.Desingularization.LogRegularModels.radical R' {m} := by
  have key : ∀ z ∈ Submodule.span R' S, z ∈ _root_.Desingularization.LogRegularModels.radical R' {m} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact hS hx
    | zero =>
      have := (mem_radical_iff_mem_ideal_radical hm (0 : R')).mpr (Ideal.zero_mem _)
      simpa using this
    | add x y _ _ hx hy =>
      have hx' := (mem_radical_iff_mem_ideal_radical hm ⟨x, hx.1⟩).mp hx
      have hy' := (mem_radical_iff_mem_ideal_radical hm ⟨y, hy.1⟩).mp hy
      exact (mem_radical_iff_mem_ideal_radical hm (⟨x, hx.1⟩ + ⟨y, hy.1⟩)).mpr (Ideal.add_mem _ hx' hy')
    | smul r x _ hx =>
      have hx' := (mem_radical_iff_mem_ideal_radical hm ⟨x, hx.1⟩).mp hx
      have := (mem_radical_iff_mem_ideal_radical hm (r * ⟨x, hx.1⟩)).mpr (Ideal.mul_mem_left _ r hx')
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact this
  intro z hz
  exact key z hz

theorem ideal_pullback_eq_monomialHull_over_center (hZc : EmptyResidualLocusClosed k) (hZg : EmptyResidualLocusDescription k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (hin : RoundInput X π II ρ₀) {R' R : Subalgebra k K} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (emptyResidualCenter X π II ρ₀)) (hR : R ∈ X)
    (h1 : (1 : K) ∉ emptyResidualCenter X π II ρ₀ R) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    _root_.Desingularization.LogRegularModels.pullback X II R' = monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (emptyResidualCenter X π II ρ₀))) (_root_.Desingularization.LogRegularModels.pullback X II) R' ∧
      Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (emptyResidualCenter X π II ρ₀))) (_root_.Desingularization.LogRegularModels.pullback X II)) R' := by
  have hX : SncSpace X π := hin.1
  have hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II := hin.2.1
  have hXn : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hX.1
  have hloc : IsLocalSubalgebra R' := (TowerComposition.isLocal_and_dominates_of_mem_normalizedBlowup hR').1
  have huniq : ∀ R0 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R0 → R0 = R := fun R0 hR0 hd0 =>
    (ChartProperties.normalVarietyProperties k).dom_eq hXn hR0 hR hloc hd0 hd
  have hpb : ∀ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K,
      _root_.Desingularization.LogRegularModels.pullback X J R' = _root_.Desingularization.LogRegularModels.spanIn R' (J R) := by
    intro J
    simp only [_root_.Desingularization.LogRegularModels.pullback]
    congr 1
    ext f
    constructor
    · rintro ⟨R0, hR0, hd0, hf⟩
      rwa [huniq R0 hR0 hd0] at hf
    · intro hf
      exact ⟨R, hR, hd, hf⟩
  have hZ : R ∈ emptyResidualLocus X π II ρ₀ := (one_notMem_emptyResidualCenter_iff hZc hin hR).mp h1
  obtain ⟨P, hP0⟩ := hZ.2.2
  have hCR := emptyResidualCenter_eq_span_of_presentation hZg hin hZ P hP0
  have hIIR := ideal_eq_span_of_residual_empty P hP0
  obtain ⟨g, hg⟩ := hin.2.2.2.1 R hR
  have hgm : g ∈ _root_.Desingularization.LogRegularModels.monomials π R := generator_mem_monomials hX hII hR P hg
  have hbl := hR'
  simp only [_root_.Desingularization.LogRegularModels.normalizedBlowup, Set.mem_setOf_eq] at hbl
  obtain ⟨R1, hR1, j, hj, hj0, A, hA, hR'A, hd1⟩ := hbl
  have hR1R : R1 = R := huniq R1 hR1 hd1
  rw [hR1R] at hj hA
  have hjR : j ∈ R := hj.1
  obtain ⟨p, -, hRp⟩ := hR'A
  have hAR' : ∀ x ∈ A, x ∈ R' := fun x hx => by
    rw [hRp]
    exact Algebra.subset_adjoin (Or.inl hx)
  have hdivR' : ∀ f ∈ emptyResidualCenter X π II ρ₀ R, f / j ∈ R' := by
    intro f hf
    apply hAR'
    rw [hA]
    apply Algebra.subset_adjoin
    have hmem : f / j ∈ Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' emptyResidualCenter X π II ρ₀ R) :=
      Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)
    have := isIntegral_algebraMap (R := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' emptyResidualCenter X π II ρ₀ R)) (A := K) (x := ⟨f / j, hmem⟩)
    exact this
  have hCR' : ∀ f ∈ emptyResidualCenter X π II ρ₀ R, f ∈ _root_.Desingularization.LogRegularModels.spanIn R' {j} := by
    intro f hf
    refine Submodule.mem_span_singleton.mpr ⟨⟨f / j, hdivR' f hf⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact div_mul_cancel₀ f hj0
  have hhullt : ∀ t ∈ hullIndices P, _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size t) = _root_.Desingularization.LogRegularModels.spanIn R {g} :=
    fun t ht => (show _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size t) = monomialHull π II R from ht).trans hg
  have hgy : ∀ t ∈ hullIndices P, g * P.coordinates.y (P.unit t) ∈ II R := by
    intro t ht
    have hgin : g ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size t) := by
      rw [hhullt t ht]
      exact Submodule.subset_span (Set.mem_singleton g)
    have := mul_mem_span_of_forall (R := R) (T := monomial P.coordinates '' P.size t)
      (U := ⋃ (j : Fin P.coefficient') (_ : j ∈ hullIndices P), (fun a => monomial P.coordinates a * P.coordinates.y (P.unit j)) '' P.size j)
      (P.coordinates.y (P.unit t)) ?_ g hgin
    · rw [hIIR, mul_comm]
      exact this
    · rintro x ⟨a, ha, rfl⟩
      apply Submodule.subset_span
      simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨t, ht, a, ha, mul_comm _ _⟩
  have hII' : _root_.Desingularization.LogRegularModels.pullback X II R' = _root_.Desingularization.LogRegularModels.spanIn R' {g * j} := by
    rw [hpb]
    apply Set.Subset.antisymm
    · have HU : (⋃ (j : Fin P.coefficient') (_ : j ∈ hullIndices P), (fun a => monomial P.coordinates a * P.coordinates.y (P.unit j)) '' P.size j) ⊆
          _root_.Desingularization.LogRegularModels.spanIn R' {g * j} := by
        intro z hz
        simp only [Set.mem_iUnion, Set.mem_image] at hz
        obtain ⟨t, ht, a, ha, rfl⟩ := hz
        have h1a : monomial P.coordinates a ∈ _root_.Desingularization.LogRegularModels.spanIn R {g} := by
          rw [← hhullt t ht]
          exact Submodule.subset_span ⟨a, ha, rfl⟩
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1a
        have hy : P.coordinates.y (P.unit t) ∈ emptyResidualCenter X π II ρ₀ R := by
          rw [hCR]
          exact Submodule.subset_span ⟨t, ht, rfl⟩
        obtain ⟨e, he⟩ := Submodule.mem_span_singleton.mp (hCR' _ hy)
        refine Submodule.mem_span_singleton.mpr ⟨⟨(c : K) * e, mul_mem (hd.1 c.2) e.2⟩, ?_⟩
        rw [Subalgebra.smul_def, smul_eq_mul] at hc he ⊢
        rw [← hc, ← he]
        show (c : K) * e * (g * j) = c * g * (e * j)
        ring
      have HII : II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R' {g * j} := by
        intro z hz
        rw [hIIR] at hz
        exact (Submodule.span_le.mpr HU) (span_mono_ring hd.1 _ hz)
      intro z hz
      exact (Submodule.span_le.mpr HII) hz
    · have hgj0 : g * j ∈ _root_.Desingularization.LogRegularModels.spanIn R (II R) := by
        refine mul_mem_span_of_forall (T := (fun t => P.coordinates.y (P.unit t)) '' hullIndices P) (U := II R) g ?_ j ?_
        · rintro x ⟨t, ht, rfl⟩
          exact Submodule.subset_span (hgy t ht)
        · rw [← hCR]
          exact hj
      have hgj : g * j ∈ _root_.Desingularization.LogRegularModels.spanIn R' (II R) := span_mono_ring hd.1 _ hgj0
      intro z hz
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      exact Submodule.smul_mem _ r hgj
  have hgjR' : g * j ∈ R' := mul_mem (hd.1 hgm.1) (hd.1 hjR)
  have hm : g * j ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (emptyResidualCenter X π II ρ₀))) R' := by
    refine ⟨hgjR', mul_ne_zero hgm.2.1 hj0, ?_⟩
    rw [hpb]
    apply spanIn_subset_radical_singleton hgjR'
    intro z hz
    simp only [Desingularization.SemistableReduction.BallPresentations.mulIdeal] at hz
    refine spanIn_subset_radical_singleton hgjR' ?_ (span_mono_ring hd.1 _ hz)
    rintro f ⟨a, ha, b, hb, rfl⟩
    obtain ⟨haR, n, hn⟩ := hgm.2.2 ha
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hn
    obtain ⟨e, he⟩ := Submodule.mem_span_singleton.mp (hCR' b hb)
    have hbR : b ∈ R := hb.1
    refine ⟨mul_mem (hd.1 haR) (hd.1 hbR), n + 1, Submodule.mem_span_singleton.mpr
      ⟨⟨a * c * b ^ n * e, mul_mem (mul_mem (mul_mem (hd.1 haR) (hd.1 c.2)) (pow_mem (hd.1 hbR) n)) e.2⟩, ?_⟩⟩
    rw [Subalgebra.smul_def, smul_eq_mul] at hc he ⊢
    show a * c * b ^ n * e * (g * j) = (a * b) ^ (n + 1)
    rw [mul_pow, pow_succ a n, pow_succ b n]
    linear_combination (a * b ^ n * ((e : K) * j)) * hc + (a * b ^ n * a ^ n) * he
  have hhull : monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (emptyResidualCenter X π II ρ₀))) (_root_.Desingularization.LogRegularModels.pullback X II) R' =
      _root_.Desingularization.LogRegularModels.spanIn R' {g * j} := by
    apply Set.Subset.antisymm
    · intro z hz
      simp only [monomialHull, Set.mem_iInter] at hz
      exact hz {g * j} ⟨Set.singleton_subset_iff.mpr hm, hII'.le⟩
    · rw [← hII']
      exact ideal_subset_monomialHull
  exact ⟨hII'.trans hhull.symm, ⟨g * j, hhull⟩⟩

theorem emptyResidualCenterBlowup_of_closed (hP : PermissibleBlowup k) (hL : LogMonomialPersists k) (hZc : EmptyResidualLocusClosed k) (hZg : EmptyResidualLocusDescription k) : EmptyResidualCenterBlowup k := by
  intro K _ _ X π II ρ₀ hin
  have hX : SncSpace X π := hin.1
  have hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II := hin.2.1
  have hC : IsPermissibleCenter X π (emptyResidualCenter X π II ρ₀) :=
    emptyResidualCenterPermissible_of_closed hZc hZg K X π II ρ₀ hin
  have hcoord : ∀ R ∈ X, (1 : K) ∉ emptyResidualCenter X π II ρ₀ R → ∃ P : LogMonomialPresentation π II R, ∃ (S : Finset (Fin P.coordinates.r)) (T : Finset (Fin P.coefficient')),
      emptyResidualCenter X π II ρ₀ R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => ((P.coordinates.e i : Kˣ) : K)) '' (S : Set (Fin P.coordinates.r)) ∪
        (fun j => P.coordinates.y (P.unit j)) '' (T : Set (Fin P.coefficient'))) := by
    intro R hR h1
    have hZ : R ∈ emptyResidualLocus X π II ρ₀ := (one_notMem_emptyResidualCenter_iff hZc hin hR).mp h1
    obtain ⟨P, hP0⟩ := hZ.2.2
    refine ⟨P, ∅, (hullIndices P).toFinset, ?_⟩
    rw [emptyResidualCenter_eq_span_of_presentation hZg hin hZ P hP0]
    simp
  have hover : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (emptyResidualCenter X π II ρ₀), ∀ R ∈ X,
      (1 : K) ∉ emptyResidualCenter X π II ρ₀ R → _root_.Desingularization.LogRegularModels.Dominates R' R →
      Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (emptyResidualCenter X π II ρ₀))) (_root_.Desingularization.LogRegularModels.pullback X II)) R' ∧
      (_root_.Desingularization.LogRegularModels.pullback X II R' ≠ monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (emptyResidualCenter X π II ρ₀))) (_root_.Desingularization.LogRegularModels.pullback X II) R' →
        OrderAtLeast (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (emptyResidualCenter X π II ρ₀))) (_root_.Desingularization.LogRegularModels.pullback X II) R' ρ₀) := by
    intro R' hR' R hR h1 hd
    obtain ⟨heq, hpr⟩ := ideal_pullback_eq_monomialHull_over_center hZc hZg hin hR' hR h1 hd
    exact ⟨hpr, fun hne => absurd heq hne⟩
  refine ⟨roundInput_blowup hP hL hin hC hcoord hover, ?_⟩
  intro R' hR' hnm P'
  rcases mem_blowup_cases hP hX hC hR' with ⟨hR'X, h1⟩ | ⟨R, hR, h1, hd⟩
  · have hnm0 : InNonMonomialLocus π II ρ₀ R' := (inNonMonomialLocus_blowup_away_iff hX hC hII hR'X h1).mp hnm
    have hnotZ : R' ∉ emptyResidualLocus X π II ρ₀ := by
      intro hZ
      exact ((one_notMem_emptyResidualCenter_iff hZc hin hR'X).mpr hZ) h1
    have hall : ∀ P : LogMonomialPresentation π II R', (residualExponents P).Nonempty := by
      intro P
      rw [Set.nonempty_iff_ne_empty]
      intro hP0
      exact hnotZ ⟨hR'X, hnm0, P, hP0⟩
    exact residualExponents_nonempty_blowup_away hX hC hII hR'X h1 hall P'
  · exact absurd (ideal_pullback_eq_monomialHull_over_center hZc hZg hin hR' hR h1 hd).1 hnm.1

theorem roundMakingResidualNonempty_of_locus (hP : PermissibleBlowup k) (hL : LogMonomialPersists k) (hZc : EmptyResidualLocusClosed k) (hZg : EmptyResidualLocusDescription k)
    (hN : ResidualExponentsIntrinsic k) : RoundMakingResidualNonempty k := by
  intro K _ _ X π II ρ₀ hin
  have hX : SncSpace X π := hin.1
  have hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II := hin.2.1
  have hC : IsPermissibleCenter X π (emptyResidualCenter X π II ρ₀) :=
    emptyResidualCenterPermissible_of_closed hZc hZg K X π II ρ₀ hin
  let T : BlowupTower X π :=
    { length := 1
      spaces := ![X, _root_.Desingularization.LogRegularModels.normalizedBlowup X (emptyResidualCenter X π II ρ₀)]
      divisors := ![π, _root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (emptyResidualCenter X π II ρ₀))]
      centers := ![emptyResidualCenter X π II ρ₀]
      space_zero := rfl
      divisor_zero := rfl
      blowup := fun i => by fin_cases i; rfl
      boundary := fun i => by fin_cases i; rfl
      permissible := fun i => by fin_cases i; exact hC }
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    exact empty_residual_center_transverse K X π II ρ₀ hin
  · intro i
    fin_cases i
    intro R hR h1
    have hcf := emptyResidualCenterHasCoordinates_of_closed hZc hZg hN K X π II ρ₀ hin R hR h1
    apply coordinatesForPrincipal_of_coordinatesFor hcf
    obtain ⟨g, hg⟩ := hin.2.2.2.1 R hR
    refine ⟨g, ?_⟩
    rw [← hg]
    exact monomialHull_congr (ideal_pullback_self hX hII hR)
  · exact emptyResidualCenterBlowup_of_closed hP hL hZc hZg K X π II ρ₀ hin

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
