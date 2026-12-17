import Desingularization.WeakFactorization.ToricTowers.StageProperties
import Desingularization.WeakFactorization.ToricTowers.SpanRadical.SpanRadical
import Desingularization.WeakFactorization.WallCharts.LocalWallIdeals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

end Desingularization.WeakFactorization.ToricTowers

namespace Desingularization.WeakFactorization.FinishingStage
open Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem subset_spanIn (R : Subalgebra k K) (A : Set K) : A ⊆ _root_.Desingularization.LogRegularModels.spanIn R A := by
  intro x hx
  exact Submodule.subset_span hx

theorem spanIn_mono (R : Subalgebra k K) {A B : Set K} (h : A ⊆ B) : _root_.Desingularization.LogRegularModels.spanIn R A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B := by
  intro x hx
  exact Submodule.span_mono h hx

theorem spanIn_subset_of_subset {R : Subalgebra k K} {A B : Set K} (h : A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B) : _root_.Desingularization.LogRegularModels.spanIn R A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B := by
  intro x hx
  exact (Submodule.span_le.mpr h) hx

theorem exists_eq_mul_of_mem_spanIn_singleton {R : Subalgebra k K} {f y : K} (h : f ∈ _root_.Desingularization.LogRegularModels.spanIn R {y}) : ∃ s ∈ R, f = s * y := by
  have h' : f ∈ Submodule.span R ({y} : Set K) := h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h'
  refine ⟨a, a.2, ?_⟩
  rw [← ha, Subalgebra.smul_def, smul_eq_mul]

theorem mul_mem_spanIn {R : Subalgebra k K} {s y : K} {A : Set K} (hs : s ∈ R) (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn R A) :
    s * y ∈ _root_.Desingularization.LogRegularModels.spanIn R A := by
  have hy' : y ∈ Submodule.span R A := hy
  have hm := Submodule.smul_mem (Submodule.span R A) (⟨s, hs⟩ : R) hy'
  rw [Subalgebra.smul_def, smul_eq_mul] at hm
  exact hm

theorem spanIn_le_of_le {R R' : Subalgebra k K} (h : R ≤ R') (A : Set K) : _root_.Desingularization.LogRegularModels.spanIn R A ⊆ _root_.Desingularization.LogRegularModels.spanIn R' A := by
  intro x hx
  have hx' : x ∈ Submodule.span R A := hx
  clear hx
  show x ∈ Submodule.span R' A
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span R' A).zero_mem
  | add y z _ _ hy hz => exact (Submodule.span R' A).add_mem hy hz
  | smul a y _ hy =>
    have hm := (Submodule.span R' A).smul_mem (⟨(a : K), h a.2⟩ : R') hy
    rw [Subalgebra.smul_def] at hm
    rw [Subalgebra.smul_def]
    exact hm

theorem span_pow_mul_eq_of_principal {R : Subalgebra k K} {N : ℕ} (I : ℕ → Set K) (gen b : ℕ → K)
    (hI : ∀ w, w < N → I w = _root_.Desingularization.LogRegularModels.spanIn R {gen w}) :
    _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ w ∈ Finset.range N, ∃ g ∈ I w, f = g ^ N * b w} =
      _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ w ∈ Finset.range N, f = gen w ^ N * b w} := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset
    rintro f ⟨w, hw, g, hg, rfl⟩
    rw [hI w (Finset.mem_range.mp hw)] at hg
    obtain ⟨s, hs, rfl⟩ := exists_eq_mul_of_mem_spanIn_singleton hg
    have e : (s * gen w) ^ N * b w = s ^ N * (gen w ^ N * b w) := by ring
    rw [e]
    exact mul_mem_spanIn (pow_mem hs N) (subset_spanIn R _ ⟨w, hw, rfl⟩)
  · apply spanIn_subset_of_subset
    rintro f ⟨w, hw, rfl⟩
    apply subset_spanIn
    refine ⟨w, hw, gen w, ?_, rfl⟩
    rw [hI w (Finset.mem_range.mp hw)]
    exact subset_spanIn R _ (Set.mem_singleton _)

theorem span_pow_mul_eq_of_principal_single {R : Subalgebra k K} {N : ℕ} (I : Set K) (g0 b : K) (hI : I = _root_.Desingularization.LogRegularModels.spanIn R {g0}) :
    _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ g ∈ I, f = g ^ N * b} = _root_.Desingularization.LogRegularModels.spanIn R {g0 ^ N * b} := by
  subst hI
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset
    rintro f ⟨g, hg, rfl⟩
    obtain ⟨s, hs, rfl⟩ := exists_eq_mul_of_mem_spanIn_singleton hg
    have e : (s * g0) ^ N * b = s ^ N * (g0 ^ N * b) := by ring
    rw [e]
    exact mul_mem_spanIn (pow_mem hs N) (subset_spanIn R _ (Set.mem_singleton _))
  · apply spanIn_subset_of_subset
    rintro f rfl
    exact subset_spanIn R _ ⟨g0, subset_spanIn R _ (Set.mem_singleton _), rfl⟩

theorem weightIdeal_eq_span_of_le {X : ToricChart k K} {c : ℤ → Fin X.dim → ℤ} {Sg : Finset ℤ} {w : ℤ} {R R' : Subalgebra k K}
    (h : R ≤ R') : _root_.Desingularization.WeakFactorization.ToricTowers.coefficientIdeal X c Sg w R' = _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.WeakFactorization.ToricTowers.coefficientIdeal X c Sg w R) := by
  unfold _root_.Desingularization.WeakFactorization.ToricTowers.coefficientIdeal
  apply Set.Subset.antisymm
  · exact spanIn_mono R' (subset_spanIn R _)
  · exact spanIn_subset_of_subset (spanIn_le_of_le h _)

private theorem dominates_trans_aux {R'' R' R : Subalgebra k K}
    (h1 : _root_.Desingularization.LogRegularModels.Dominates R'' R')
    (h2 : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    _root_.Desingularization.LogRegularModels.Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem stageIdeal_at_ancestor {S : _root_.Desingularization.WeakFactorization.ToricTowers.WallSideData k K L} {T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor} {r : ℕ} (Sg : Finset ℤ) {x R0 R : Subalgebra k K}
    (a : _root_.Desingularization.WeakFactorization.ToricTowers.ToricAnchor S T r x R0) (hx : x ∈ S.wallSpace.space) (hR0 : R0 ∈ T.last) (h1 : _root_.Desingularization.LogRegularModels.Dominates R R0) (h2 : _root_.Desingularization.LogRegularModels.Dominates R0 x)
    (ha : _root_.Desingularization.WeakFactorization.ToricTowers.anchorOf S T r x R0 = some a) (hxU : ∀ x' ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R x' → x' = x)
    (hR0U : ∀ R1 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R1 → R1 = R0) :
    _root_.Desingularization.WeakFactorization.ToricTowers.towerWeightSumIdeal S T r Sg R = _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ w ∈ Finset.range S.bound, ∃ g ∈ _root_.Desingularization.WeakFactorization.ToricTowers.coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w R,
        f = g ^ S.bound * (S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap)} := by
  unfold _root_.Desingularization.WeakFactorization.ToricTowers.towerWeightSumIdeal
  congr 1
  ext f
  constructor
  · rintro ⟨x', hx', R1, hR1, d1, d2, a', ha', w, hw, g, hg, rfl⟩
    obtain rfl := hR0U R1 hR1 d1
    obtain rfl := hxU x' hx' (dominates_trans_aux d1 d2)
    rw [ha] at ha'
    obtain rfl := Option.some.inj ha'
    exact ⟨w, hw, g, hg, rfl⟩
  · rintro ⟨w, hw, g, hg, rfl⟩
    exact ⟨x, hx, R0, hR0, h1, h2, a, ha, w, hw, g, hg, rfl⟩

theorem weightIdeal_at_ancestor {S : _root_.Desingularization.WeakFactorization.ToricTowers.WallSideData k K L} {T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor} {r : ℕ} (Sg : Finset ℤ) (w : ℕ)
    {x R0 R : Subalgebra k K}
    (a : _root_.Desingularization.WeakFactorization.ToricTowers.ToricAnchor S T r x R0) (hx : x ∈ S.wallSpace.space) (hR0 : R0 ∈ T.last) (h1 : _root_.Desingularization.LogRegularModels.Dominates R R0) (h2 : _root_.Desingularization.LogRegularModels.Dominates R0 x)
    (ha : _root_.Desingularization.WeakFactorization.ToricTowers.anchorOf S T r x R0 = some a) (hxU : ∀ x' ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R x' → x' = x)
    (hR0U : ∀ R1 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R1 → R1 = R0) :
    _root_.Desingularization.WeakFactorization.ToricTowers.towerWeightIdeal S T r Sg w R = _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ g ∈ _root_.Desingularization.WeakFactorization.ToricTowers.coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w R,
        f = g ^ S.bound * (S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap)} := by
  unfold _root_.Desingularization.WeakFactorization.ToricTowers.towerWeightIdeal
  congr 1
  ext f
  constructor
  · rintro ⟨x', hx', R1, hR1, d1, d2, a', ha', g, hg, rfl⟩
    obtain rfl := hR0U R1 hR1 d1
    obtain rfl := hxU x' hx' (dominates_trans_aux d1 d2)
    rw [ha] at ha'
    obtain rfl := Option.some.inj ha'
    exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨x, hx, R0, hR0, h1, h2, a, ha, g, hg, rfl⟩

end Desingularization.WeakFactorization.FinishingStage

namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization
universe u

open FinishingStage

section
variable (k : Type u) [Field k] [PerfectField k]

private theorem dominates_trans_aux' {K : Type u} [Field K] [Algebra k K] {R'' R' R : Subalgebra k K}
    (h1 : _root_.Desingularization.LogRegularModels.Dominates R'' R')
    (h2 : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    _root_.Desingularization.LogRegularModels.Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem isLocal_of_mem_normal {K : Type u} [Field K] [Algebra k K]
    {W : _root_.Desingularization.LogRegularModels.Model k K}
    (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, -, p, hp, rfl⟩ := hR
  exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp

private theorem eq_of_dominates_local {K : Type u} [Field K] [Algebra k K]
    {W : _root_.Desingularization.LogRegularModels.Model k K}
    (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {S R1 R2 : Subalgebra k K}
    (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) (h1 : R1 ∈ W) (h2 : R2 ∈ W)
    (d1 : _root_.Desingularization.LogRegularModels.Dominates S R1)
    (d2 : _root_.Desingularization.LogRegularModels.Dominates S R2) : R1 = R2 := by
  obtain ⟨O, hO, hOS⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isValuationSubalgebra_dominates hS
  exact hW.2 R1 h1 R2 h2 O hO (dominates_trans_aux' k hOS d1) (dominates_trans_aux' k hOS d2)

theorem exists_dominated_of_mem_tower {K : Type u} [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T' : MonomialTowers.BlowupTower X D)
    (hV : ∀ q, _root_.Desingularization.LogRegularModels.IsNormalVariety (T'.spaces q)) :
    ∀ m (hm : m ≤ T'.length), ∀ R' ∈ T'.spaces ⟨m, by omega⟩, ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R ∧
      T'.divisors ⟨m, by omega⟩ R' ⊆ _root_.Desingularization.LogRegularModels.spanIn R' (D R) := by
  intro m
  induction m with
  | zero =>
    intro hm R' hR'
    have e : (⟨0, by omega⟩ : Fin (T'.length + 1)) = 0 := Fin.ext rfl
    rw [e, T'.space_zero] at hR'
    refine ⟨R', hR', ⟨le_rfl, subset_rfl⟩, ?_⟩
    rw [e, T'.divisor_zero]
    exact subset_spanIn R' _
  | succ m ih =>
    intro hm R' hR'
    let i : Fin T'.length := ⟨m, by omega⟩
    have e : (⟨m + 1, by omega⟩ : Fin (T'.length + 1)) = i.succ := Fin.ext rfl
    have hR'loc := isLocal_of_mem_normal k (hV _) hR'
    rw [e, T'.blowup i] at hR'
    obtain ⟨R1, hR1, -, -, -, -, -, -, dR'R1⟩ := hR'
    obtain ⟨R, hRX, dR1R, hsub⟩ := ih (by omega) R1 hR1
    refine ⟨R, hRX, dominates_trans_aux' k dR'R1 dR1R, ?_⟩
    rw [e, T'.boundary i]
    unfold _root_.Desingularization.LogRegularModels.pullback
    apply FinishingStage.spanIn_subset_of_subset
    rintro f ⟨R2, hR2, dR'R2, hf⟩
    obtain rfl := eq_of_dominates_local k (hV i.castSucc) hR'loc hR2 hR1 dR'R2 dR'R1
    unfold mulIdeal at hf
    refine FinishingStage.spanIn_subset_of_subset ?_ (FinishingStage.spanIn_le_of_le dR'R2.1 _ hf)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hbR : b ∈ R' := dR'R2.1 (((T'.permissible i).1.2 R2 hR2).1 hb)
    have haR : a ∈ _root_.Desingularization.LogRegularModels.spanIn R' (D R) :=
      FinishingStage.spanIn_le_of_le dR'R2.1 _ (hsub ha)
    rw [mul_comm]
    exact FinishingStage.mul_mem_spanIn hbR haR

theorem exists_dominated_of_mem_last {K : Type u} [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T' : MonomialTowers.BlowupTower X D)
    (hV : ∀ q, _root_.Desingularization.LogRegularModels.IsNormalVariety (T'.spaces q)) {R' : Subalgebra k K} (hR' : R' ∈ T'.last) :
    ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R ∧ T'.lastDivisor R' ⊆ _root_.Desingularization.LogRegularModels.spanIn R' (D R) ∧ ∀ R1 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R1 → R1 = R := by
  have hR'loc := isLocal_of_mem_normal k (hV _) hR'
  obtain ⟨R, hRX, dR'R, hsub⟩ := exists_dominated_of_mem_tower k T' hV T'.length le_rfl R' hR'
  have hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X := T'.space_zero ▸ hV 0
  exact ⟨R, hRX, dR'R, hsub, fun R1 hR1 d => eq_of_dominates_local k hX hR'loc hR1 hRX d dR'R⟩

theorem finishing_stage_data {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]
    {S : WallSideData k K L} {T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor} {r : ℕ} {T1 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor}
    {done doneS : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K)} (T' : MonomialTowers.BlowupTower T1.last T1.lastDivisor) (hy : TowerHypotheses S T r)
    (hI : TowerInvariant S T r T1 done doneS) (hV' : ∀ q, _root_.Desingularization.LogRegularModels.IsNormalVariety (T'.spaces q)) {R' : Subalgebra k K} (hR' : R' ∈ T'.last) :
    ∃ R ∈ T1.last, _root_.Desingularization.LogRegularModels.Dominates R' R ∧ T'.lastDivisor R' ⊆ _root_.Desingularization.LogRegularModels.spanIn R' (T1.lastDivisor R) ∧
      (∀ R1 ∈ T1.last, _root_.Desingularization.LogRegularModels.Dominates R' R1 → R1 = R) ∧
      ∃ x ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R x ∧ (∀ x' ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R x' → x' = x) ∧
        (∀ x' ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R' x' → x' = x) ∧
      ∃ R0 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R0 ∧ _root_.Desingularization.LogRegularModels.Dominates R0 x ∧ (∀ R1 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R1 → R1 = R0) ∧
        (∀ R1 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R' R1 → R1 = R0) ∧ ∃ a, anchorOf S T r x R0 = some a := by
  obtain ⟨R, hR, dR'R, hsub, huniq⟩ := exists_dominated_of_mem_last k T' hV' hR'
  have hR'loc := isLocal_of_mem_normal k (hV' _) hR'
  have hRloc := isLocal_of_mem_normal k ((hI.regular_variety_stages _).2) hR
  have hW := S.wallSpace.isVariety_space
  obtain ⟨x, hx, dRx⟩ := hI.over_last R hR
  obtain ⟨R0, hR0, dRR0, dR0x, a, ha, -⟩ := hI.tracked_last x hx R hR dRx
  have hTl : _root_.Desingularization.LogRegularModels.IsNormalVariety T.last := (hy.regular_variety_stages _).2
  refine ⟨R, hR, dR'R, hsub, huniq, x, hx, dRx, ?_, ?_, R0, hR0, dRR0, dR0x, ?_, ?_, a, ha⟩
  · exact fun x' hx' d => eq_of_dominates_local k hW hRloc hx' hx d dRx
  · exact fun x' hx' d => eq_of_dominates_local k hW hR'loc hx' hx d (dominates_trans_aux' k dR'R dRx)
  · exact fun R1 hR1 d => eq_of_dominates_local k hTl hRloc hR1 hR0 d dRR0
  · exact fun R1 hR1 d => eq_of_dominates_local k hTl hR'loc hR1 hR0 d (dominates_trans_aux' k dR'R dRR0)

end

end Desingularization.WeakFactorization.ToricTowers
