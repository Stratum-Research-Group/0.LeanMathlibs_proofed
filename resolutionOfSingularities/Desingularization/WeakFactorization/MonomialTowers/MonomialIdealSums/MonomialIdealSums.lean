import Desingularization.WeakFactorization.MonomialTowers.PairPrincipalizable
import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.Pullbacks
import Desingularization.WeakFactorization.MonomialTowers.TowerAppend
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.Domination
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.RoundInputs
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
namespace Desingularization.WeakFactorization.MonomialTowers.MonomialIdealSums
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R' S := by
  intro x hx
  have : x ∈ _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R S) := Submodule.subset_span hx
  rwa [Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_spanIn_of_le h] at this

theorem pullback_spanIn (W : _root_.Desingularization.LogRegularModels.Model k K) (S : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R1 : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.pullback W (fun R => _root_.Desingularization.LogRegularModels.spanIn R (S R)) R1 = _root_.Desingularization.LogRegularModels.pullback W S R1 := by
  apply Set.Subset.antisymm
  · refine Submodule.span_le.2 fun f hf => ?_
    obtain ⟨R, hR, hd, hf⟩ := hf
    exact Submodule.span_mono (show S R ⊆ {f | ∃ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R1 R ∧ f ∈ S R} from
      fun g hg => ⟨R, hR, hd, hg⟩) (spanIn_subset_of_le hd.1 _ hf)
  · refine Submodule.span_mono fun f hf => ?_
    obtain ⟨R, hR, hd, hf⟩ := hf
    exact ⟨R, hR, hd, Submodule.subset_span hf⟩

theorem pullback_iUnion (W : _root_.Desingularization.LogRegularModels.Model k K) {ι : Sort*} (S : ι → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R1 : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.pullback W (fun R => ⋃ i, S i R) R1 = _root_.Desingularization.LogRegularModels.spanIn R1 (⋃ i, _root_.Desingularization.LogRegularModels.pullback W (S i) R1) := by
  apply Set.Subset.antisymm
  · refine Submodule.span_le.2 fun f hf => ?_
    obtain ⟨R, hR, hd, hf⟩ := hf
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hf
    exact Submodule.subset_span (Set.mem_iUnion.2 ⟨i, Submodule.subset_span ⟨R, hR, hd, hi⟩⟩)
  · refine Submodule.span_le.2 fun f hf => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hf
    refine Submodule.span_mono (fun g hg => ?_) hi
    obtain ⟨R, hR, hd, hg⟩ := hg
    exact ⟨R, hR, hd, Set.mem_iUnion.2 ⟨i, hg⟩⟩

theorem pullback_union (W : _root_.Desingularization.LogRegularModels.Model k K) (A B : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R1 : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.pullback W (fun R => A R ∪ B R) R1 = _root_.Desingularization.LogRegularModels.spanIn R1 (_root_.Desingularization.LogRegularModels.pullback W A R1 ∪ _root_.Desingularization.LogRegularModels.pullback W B R1) := by
  apply Set.Subset.antisymm
  · refine Submodule.span_le.2 fun f hf => ?_
    obtain ⟨R, hR, hd, hf⟩ := hf
    rcases hf with hf | hf
    · exact Submodule.subset_span (Or.inl (Submodule.subset_span ⟨R, hR, hd, hf⟩))
    · exact Submodule.subset_span (Or.inr (Submodule.subset_span ⟨R, hR, hd, hf⟩))
  · refine Submodule.span_le.2 fun f hf => ?_
    rcases hf with hf | hf
    · refine Submodule.span_mono (fun g hg => ?_) hf
      obtain ⟨R, hR, hd, hg⟩ := hg
      exact ⟨R, hR, hd, Or.inl hg⟩
    · refine Submodule.span_mono (fun g hg => ?_) hf
      obtain ⟨R, hR, hd, hg⟩ := hg
      exact ⟨R, hR, hd, Or.inr hg⟩

theorem pullback_addIdeal (W : _root_.Desingularization.LogRegularModels.Model k K) (A B : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R1 : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.pullback W (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal A B) R1 = _root_.Desingularization.LogRegularModels.pullback W (fun R => A R ∪ B R) R1 :=
  pullback_spanIn W (fun R => A R ∪ B R) R1

theorem pullback_congr {W : _root_.Desingularization.LogRegularModels.Model k K} {I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, I R = I' R) (R1 : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.pullback W I R1 = _root_.Desingularization.LogRegularModels.pullback W I' R1 := by
  unfold _root_.Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem principal_monomial_congr {π J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (e : J R = J' R)
    (h : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J R) : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J' R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J' R := by
  unfold Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt _root_.Desingularization.LogRegularModels.IsMonomialIdeal
  rw [← e]
  exact h

def mergedIdeals {m : ℕ} (X : _root_.Desingularization.LogRegularModels.Model k K) (J : Fin (m + 2) → _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Fin (m + 1) → _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  Fin.cons (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (J 0) (J 1))) (fun t => _root_.Desingularization.LogRegularModels.pullback X (J t.succ.succ))

theorem mergedIdeals_zero {m : ℕ} (X : _root_.Desingularization.LogRegularModels.Model k K) (J : Fin (m + 2) → _root_.Desingularization.LogRegularModels.IdealSheaf k K) :
    mergedIdeals X J 0 = _root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (J 0) (J 1)) := by
  simp [mergedIdeals]

theorem mergedIdeals_succ {m : ℕ} (X : _root_.Desingularization.LogRegularModels.Model k K) (J : Fin (m + 2) → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (t : Fin m) :
    mergedIdeals X J t.succ = _root_.Desingularization.LogRegularModels.pullback X (J t.succ.succ) := by
  simp [mergedIdeals]

theorem pullback_sumIdeal {m : ℕ} (X : _root_.Desingularization.LogRegularModels.Model k K) (J : Fin m → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R1 : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.pullback X (sumIdeal J) R1 = _root_.Desingularization.LogRegularModels.spanIn R1 (⋃ t, _root_.Desingularization.LogRegularModels.pullback X (J t) R1) :=
  (pullback_spanIn X (fun R => ⋃ t, J t R) R1).trans (pullback_iUnion X J R1)

theorem sumIdeal_mergedIdeals {m : ℕ} (X : _root_.Desingularization.LogRegularModels.Model k K) (J : Fin (m + 2) → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R1 : Subalgebra k K) :
    sumIdeal (mergedIdeals X J) R1 = _root_.Desingularization.LogRegularModels.pullback X (sumIdeal J) R1 := by
  rw [pullback_sumIdeal]
  show _root_.Desingularization.LogRegularModels.spanIn R1 (⋃ t, mergedIdeals X J t R1) = _
  have h01 : ∀ y, y ∈ _root_.Desingularization.LogRegularModels.pullback X (J 0) R1 ∨ y ∈ _root_.Desingularization.LogRegularModels.pullback X (J 1) R1 → y ∈ mergedIdeals X J 0 R1 := by
    intro y hy
    rw [mergedIdeals_zero, pullback_addIdeal, pullback_union]
    exact Submodule.subset_span hy
  apply Set.Subset.antisymm
  · refine Submodule.span_le.2 fun x hx => ?_
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hx
    induction t using Fin.cases with
    | zero =>
      rw [mergedIdeals_zero, pullback_addIdeal, pullback_union] at ht
      refine Submodule.span_mono ?_ ht
      rintro y (hy | hy)
      · exact Set.mem_iUnion.2 ⟨0, hy⟩
      · exact Set.mem_iUnion.2 ⟨1, hy⟩
    | succ s =>
      rw [mergedIdeals_succ] at ht
      exact Submodule.subset_span (Set.mem_iUnion.2 ⟨s.succ.succ, ht⟩)
  · refine Submodule.span_le.2 fun x hx => ?_
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hx
    induction t using Fin.cases with
    | zero => exact Submodule.subset_span (Set.mem_iUnion.2 ⟨0, h01 x (Or.inl ht)⟩)
    | succ s =>
      induction s using Fin.cases with
      | zero =>
        rw [Fin.succ_zero_eq_one'] at ht
        exact Submodule.subset_span (Set.mem_iUnion.2 ⟨0, h01 x (Or.inr ht)⟩)
      | succ s =>
        exact Submodule.subset_span (Set.mem_iUnion.2 ⟨s.succ, by rw [mergedIdeals_succ]; exact ht⟩)

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem tower_snc (hP : PermissibleBlowup k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (hX : SncSpace X π) :
    ∀ i, SncSpace (T.spaces i) (T.divisors i) := by
  intro i
  induction i using Fin.induction with
  | zero => rw [T.space_zero, T.divisor_zero]; exact hX
  | succ i ih => rw [T.blowup i, T.boundary i]; exact (hP K _ _ _ ih (T.permissible i)).1

theorem tower_principal_monomial (hP : PermissibleBlowup k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (hX : SncSpace X π)
    (hJi : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) (hJ : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J R) :
    ∀ i, ∀ R ∈ T.spaces i, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X J) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal (T.divisors i) (_root_.Desingularization.LogRegularModels.pullback X J) R := by
  intro i
  induction i using Fin.induction with
  | zero =>
    intro R hR
    rw [T.space_zero] at hR
    rw [T.divisor_zero]
    exact principal_monomial_congr ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_self hX.is_variety hJi hR).symm (hJ R hR)
  | succ i ih =>
    intro R' hR'
    have hS := tower_snc hP T hX i.castSucc
    have hO := T.liesOver i.castSucc
    have hIi : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (T.spaces i.castSucc) (_root_.Desingularization.LogRegularModels.pullback X J) :=
      ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_idl hX.is_variety (TowerComposition.isOpenSubspace_self hS.is_variety) hO hJi).1
    have hN := hP K _ _ _ hS (T.permissible i)
    rw [T.blowup i] at hR'
    rw [T.boundary i]
    obtain ⟨-, h⟩ := MonomialIdealPairs.pullback_principal_monomial (MonomialIdealPairs.birational_algebra_facts k) hS hN.1.is_variety (fun R' hR' => MonomialIdealPairs.exists_dominated_of_mem_normalizedBlowup hR')
      (fun R hR => ((T.permissible i).1.2 R hR).1) hIi ih
    obtain ⟨R, hR, hd, -, -, -, -, -, hPr, hM⟩ := h R' hR'
    have e : _root_.Desingularization.LogRegularModels.pullback (T.spaces i.castSucc) (_root_.Desingularization.LogRegularModels.pullback X J) R' = _root_.Desingularization.LogRegularModels.pullback X J R' :=
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_pull hX.is_variety hS.is_variety hO (TowerComposition.isLocal_and_dominates_of_mem_normalizedBlowup hR').1 ⟨R, hR, hd⟩
    exact principal_monomial_congr e ⟨hPr, hM⟩

theorem exists_tower_principalizing_sum (hP : PermissibleBlowup k) (hT : TowerConcatenation k) (h2 : MonomialPairPrincipalizable k) :
    ∀ (m : ℕ) (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (J : Fin m → _root_.Desingularization.LogRegularModels.IdealSheaf k K),
    SncSpace X π → (∀ t, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (J t)) → (∀ t, ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (J t) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π (J t) R) →
    ∃ T : BlowupTower X π, T.ConditionAlpha ∧ (∀ i : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces i.castSucc) (T.divisors i.castSucc) (T.centers i)) ∧
      ∀ R ∈ T.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X (sumIdeal J)) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X (sumIdeal J)) R
  | 0, X, π, J, _, _, _ => by
    refine ⟨InvariantRounds.trivialTower X π, fun i => i.elim0, fun i => i.elim0, fun R _ => ?_⟩
    have z : _root_.Desingularization.LogRegularModels.spanIn R ({0} : Set K) = {0} := by simp [_root_.Desingularization.LogRegularModels.spanIn]
    have e : _root_.Desingularization.LogRegularModels.pullback X (sumIdeal J) R = {0} := by
      rw [pullback_sumIdeal, Set.iUnion_of_empty]
      simp [_root_.Desingularization.LogRegularModels.spanIn]
    refine ⟨⟨0, e.trans z.symm⟩, ?_⟩
    show _root_.Desingularization.LogRegularModels.pullback X (sumIdeal J) R = _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.pullback X (sumIdeal J) R ∩ _root_.Desingularization.LogRegularModels.monomials _ R)
    have hE : ({0} : Set K) ∩ _root_.Desingularization.LogRegularModels.monomials (InvariantRounds.trivialTower X π).lastDivisor R = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, h⟩
      exact h.2.1 rfl
    rw [e, hE]
    simp [_root_.Desingularization.LogRegularModels.spanIn]
  | 1, X, π, J, hX, hJi, hJ => by
    obtain ⟨T, hTa, hTo, hT2⟩ := h2 K X π (J 0) (J 0) hX (hJi 0) (hJi 0) (hJ 0) (hJ 0)
    refine ⟨T, hTa, hTo, fun R hR => ?_⟩
    have hf : (fun R => J 0 R ∪ J 0 R) = (fun R => ⋃ t, J t R) := by
      funext R0
      rw [Set.union_self]
      ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun h => ⟨0, h⟩, fun ⟨t, ht⟩ => by rwa [Subsingleton.elim t 0] at ht⟩
    have e : _root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (J 0) (J 0)) R = _root_.Desingularization.LogRegularModels.pullback X (sumIdeal J) R := by
      rw [pullback_addIdeal, hf]
      exact (pullback_spanIn X (fun R => ⋃ t, J t R) R).symm
    exact principal_monomial_congr e (hT2 R hR)
  | m + 2, X, π, J, hX, hJi, hJ => by
    obtain ⟨T, hTa, hTo, hT2⟩ := h2 K X π (J 0) (J 1) hX (hJi 0) (hJi 1) (hJ 0) (hJ 1)
    have hS : SncSpace T.last T.lastDivisor := tower_snc hP T hX _
    have hO : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver T.last X := T.liesOver (Fin.last T.length)
    have hJ'i : ∀ t, _root_.Desingularization.LogRegularModels.IsCoherentIdeal T.last (mergedIdeals X J t) := by
      intro t
      induction t using Fin.cases with
      | zero =>
        rw [mergedIdeals_zero]
        exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_idl hX.is_variety (TowerComposition.isOpenSubspace_self hS.is_variety) hO
          ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).ops (hJi 0) (hJi 1)).2.1).1
      | succ s =>
        rw [mergedIdeals_succ]
        exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_idl hX.is_variety (TowerComposition.isOpenSubspace_self hS.is_variety) hO (hJi _)).1
    have hJ' : ∀ t, ∀ R ∈ T.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (mergedIdeals X J t) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal T.lastDivisor (mergedIdeals X J t) R := by
      intro t
      induction t using Fin.cases with
      | zero => rw [mergedIdeals_zero]; exact hT2
      | succ s => rw [mergedIdeals_succ]; exact tower_principal_monomial hP T hX (hJi _) (hJ _) _
    obtain ⟨T', hTa', hTo', hT'⟩ := exists_tower_principalizing_sum hP hT h2 (m + 1) T.last T.lastDivisor (mergedIdeals X J) hS hJ'i hJ'
    obtain ⟨T'', hl, hlD, hsteps, hpp⟩ := hT K X π T T' hX
    refine ⟨T'', ?_, ?_, ?_⟩
    · intro i R hR h1
      rcases hsteps i with ⟨j, hx, hd, hc⟩ | ⟨j, hx, hd, hc⟩
      · rw [hx] at hR; rw [hc] at h1 ⊢; rw [hd]; exact hTa j R hR h1
      · rw [hx] at hR; rw [hc] at h1 ⊢; rw [hd]; exact hTa' j R hR h1
    · intro i
      rcases hsteps i with ⟨j, hx, hd, hc⟩ | ⟨j, hx, hd, hc⟩
      · rw [hx, hd, hc]; exact hTo j
      · rw [hx, hd, hc]; exact hTo' j
    · intro R hR
      change R ∈ T''.last at hR
      rw [hl] at hR
      have e : _root_.Desingularization.LogRegularModels.pullback X (sumIdeal J) R = _root_.Desingularization.LogRegularModels.pullback T.last (sumIdeal (mergedIdeals X J)) R := by
        rw [← hpp (sumIdeal J) (Fin.last _) R hR]
        exact pullback_congr (fun R1 _ => (sumIdeal_mergedIdeals X J R1).symm) R
      rw [hlD]
      exact principal_monomial_congr e.symm (hT' R hR)

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem monomial_sum_of_pair (hP : PermissibleBlowup k) (hT : TowerConcatenation k) (h2 : Desingularization.WeakFactorization.MonomialTowers.MonomialPairPrincipalizable k) : Desingularization.WeakFactorization.MonomialTowers.MonomialSum k :=
  fun _ _ _ X π m J hX hJi hJ => exists_tower_principalizing_sum hP hT h2 m X π J hX hJi hJ

end Desingularization.WeakFactorization.MonomialTowers.MonomialIdealSums
