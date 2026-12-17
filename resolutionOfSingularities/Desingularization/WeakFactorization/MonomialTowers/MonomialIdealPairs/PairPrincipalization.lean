import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.TowerCons
import Desingularization.WeakFactorization.MonomialTowers.PairPrincipalizable
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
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
namespace Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
open Desingularization.SemistableReduction.BallPresentations

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pullback_congr {X : _root_.Desingularization.LogRegularModels.Model k K} {A B : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ X, A R = B R) (S : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.pullback X A S = _root_.Desingularization.LogRegularModels.pullback X B S := by
  simp only [_root_.Desingularization.LogRegularModels.pullback]
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

variable [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k)
include F

private theorem dominates_le' {S R : Subalgebra k K} (h : _root_.Desingularization.LogRegularModels.Dominates S R) : R ≤ S := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at h
  exact h.1

private theorem dominates_trans' {S R' R : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates S R') (h2 : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    _root_.Desingularization.LogRegularModels.Dominates S R := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at *
  exact ⟨le_trans h2.1 h1.1, h2.2.trans h1.2⟩

private theorem dominates_refl' (S : Subalgebra k K) : _root_.Desingularization.LogRegularModels.Dominates S S := by
  unfold _root_.Desingularization.LogRegularModels.Dominates
  exact ⟨le_rfl, subset_rfl⟩

private theorem spanIn_subset_of_le' {R S : Subalgebra k K} (h : R ≤ S) {s t : Set K}
    (hst : s ⊆ _root_.Desingularization.LogRegularModels.spanIn S t) : _root_.Desingularization.LogRegularModels.spanIn R s ⊆ _root_.Desingularization.LogRegularModels.spanIn S t := by
  intro x hx
  change x ∈ Submodule.span R s at hx
  change x ∈ Submodule.span S t
  induction hx using Submodule.span_induction with
  | mem y hy => exact hst hy
  | zero => exact (Submodule.span S t).zero_mem
  | add y z _ _ hy hz => exact (Submodule.span S t).add_mem hy hz
  | smul r y _ hy =>
    have e : r • y = (⟨(r : K), h r.2⟩ : S) • y := rfl
    rw [e]
    exact (Submodule.span S t).smul_mem _ hy

private theorem pullback_addIdeal_of_mem' {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (A B : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {S : Subalgebra k K} (hS : S ∈ X) :
    _root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal A B) S = Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal A B S := by
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S := by
    obtain ⟨Aff, -, hSA, -⟩ := F.normal_variety.pt hX hS
    exact (F.subalgebra_spectrum.spec_iff.mp hSA).1
  apply Set.Subset.antisymm
  · simp only [_root_.Desingularization.LogRegularModels.pullback, Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal]
    apply spanIn_subset_of_le' F le_rfl
    rintro f ⟨R, hR, hd, hf⟩
    have e : R = S := F.normal_variety.dom_eq hX hR hS hloc hd (dominates_refl' F S)
    subst e
    exact hf
  · intro f hf
    simp only [_root_.Desingularization.LogRegularModels.pullback]
    exact Submodule.subset_span ⟨S, hS, dominates_refl' F S, hf⟩

private theorem pullback_addIdeal_pullback' {X X' : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (hO : ∀ R' ∈ X', ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R) (J0 J1 : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    {S R' : Subalgebra k K} (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) (hR' : R' ∈ X') (hSR' : _root_.Desingularization.LogRegularModels.Dominates S R') :
    _root_.Desingularization.LogRegularModels.pullback X' (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (_root_.Desingularization.LogRegularModels.pullback X J0) (_root_.Desingularization.LogRegularModels.pullback X J1)) S =
      _root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal J0 J1) S := by
  apply Set.Subset.antisymm
  · simp only [_root_.Desingularization.LogRegularModels.pullback, Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal]
    apply spanIn_subset_of_le' F le_rfl
    rintro f ⟨R1, hR1, hd1, hf⟩
    apply spanIn_subset_of_le' F (dominates_le' F hd1) _ hf
    rintro y (hy | hy)
    · apply spanIn_subset_of_le' F (dominates_le' F hd1) _ hy
      rintro g ⟨R, hR, hd, hg⟩
      exact Submodule.subset_span ⟨R, hR, dominates_trans' F hd1 hd, Submodule.subset_span (Or.inl hg)⟩
    · apply spanIn_subset_of_le' F (dominates_le' F hd1) _ hy
      rintro g ⟨R, hR, hd, hg⟩
      exact Submodule.subset_span ⟨R, hR, dominates_trans' F hd1 hd, Submodule.subset_span (Or.inr hg)⟩
  · simp only [_root_.Desingularization.LogRegularModels.pullback, Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal]
    apply spanIn_subset_of_le' F le_rfl
    rintro f ⟨R, hR, hd, hf⟩
    obtain ⟨R1, hR1, hd1⟩ := hO R' hR'
    have e : R1 = R := F.normal_variety.dom_eq hX hR1 hR hS (dominates_trans' F hSR' hd1) hd
    subst e
    apply Submodule.subset_span
    refine ⟨R', hR', hSR', ?_⟩
    apply spanIn_subset_of_le' F (dominates_le' F hd1) _ hf
    rintro y (hy | hy)
    · exact Submodule.subset_span (Or.inl (Submodule.subset_span ⟨R1, hR1, hd1, hy⟩))
    · exact Submodule.subset_span (Or.inr (Submodule.subset_span ⟨R1, hR1, hd1, hy⟩))

theorem exists_tower_principalizing_pair (hP : PermissibleBlowup k) (hCC : CoordinateChart' k) (μ : ℕ ×ₗ ℕ) :
    ∀ (X : _root_.Desingularization.LogRegularModels.Model k K) (π J0 J1 : _root_.Desingularization.LogRegularModels.IdealSheaf k K), badPairMeasure X π J0 J1 = μ → SncSpace X π → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J0 → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J1 →
    (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J0 R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J0 R) → (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J1 R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J1 R) →
    ∃ T : BlowupTower X π, T.ConditionAlpha ∧ (∀ i : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces i.castSucc) (T.divisors i.castSucc) (T.centers i)) ∧
      ∀ R ∈ T.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal J0 J1)) R ∧
        _root_.Desingularization.LogRegularModels.IsMonomialIdeal T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal J0 J1)) R := by
  induction μ using WellFoundedLT.induction with
  | _ μ ih =>
  intro X π J0 J1 hμ hX hJ0i hJ1i hJ0 hJ1
  by_cases hB : (badPairs X π J0 J1).Nonempty
  · obtain ⟨ξ, η, hξ, hη, hne, hlt⟩ :=
      exists_component_pair_blowup_measure_lt F hP hCC hX hJ0i hJ1i hJ0 hJ1 hB
    have hX' := normalizedBlowup_snc F hP hX hξ hη hne
    have hO : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η), ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R :=
      fun R' h => exists_dominated_of_mem_normalizedBlowup h
    have hCsub : ∀ R ∈ X, intersectionCentre ξ η R ⊆ R := fun R _ => intersectionCentre_subset ξ η R
    obtain ⟨hJ0i', hJ0'⟩ := pullback_principal_monomial F hX hX'.is_variety hO hCsub hJ0i hJ0
    obtain ⟨hJ1i', hJ1'⟩ := pullback_principal_monomial F hX hX'.is_variety hO hCsub hJ1i hJ1
    have hJ0'' : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η),
        Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X J0) R ∧
          _root_.Desingularization.LogRegularModels.IsMonomialIdeal (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η))) (_root_.Desingularization.LogRegularModels.pullback X J0) R := by
      intro R hR
      obtain ⟨_, _, _, _, _, _, _, _, h1, h2⟩ := hJ0' R hR
      exact ⟨h1, h2⟩
    have hJ1'' : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η),
        Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X J1) R ∧
          _root_.Desingularization.LogRegularModels.IsMonomialIdeal (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η))) (_root_.Desingularization.LogRegularModels.pullback X J1) R := by
      intro R hR
      obtain ⟨_, _, _, _, _, _, _, _, h1, h2⟩ := hJ1' R hR
      exact ⟨h1, h2⟩
    obtain ⟨T', hα, hoff, hlast⟩ := ih _ (hμ ▸ hlt) _ _ _ _ rfl hX' hJ0i' hJ1i' hJ0'' hJ1''
    have hC := permissible_intersectionCentre F hX hξ hη hne
    refine ⟨towerCons T' hC, ?_, ?_, ?_⟩
    · exact towerCons_alpha T' hC
        (fun R hR h1 => boundaryCentre_intersectionCentre F hX hξ hη hne hR h1) hα
    · exact towerCons_off T' hC (intersectionCentre_off F hX hξ) hoff
    · obtain ⟨hl1, hl2⟩ := towerCons_last T' hC
      rw [hl1, hl2]
      intro S hS
      obtain ⟨hp, hm⟩ := hlast S hS
      obtain ⟨hSloc, R', hR', hSR'⟩ := tower_last_dominates F hX'.is_variety T' S hS
      have E := pullback_addIdeal_pullback' F hX.is_variety hO J0 J1 hSloc hR' hSR'
      refine ⟨?_, ?_⟩
      · obtain ⟨g, hg⟩ := hp
        rw [E] at hg
        exact ⟨g, hg⟩
      · unfold _root_.Desingularization.LogRegularModels.IsMonomialIdeal at hm ⊢
        rw [E] at hm
        exact hm
  · have hB' : badPairs X π J0 J1 = ∅ := Set.not_nonempty_iff_eq_empty.mp hB
    have hsum := sum_principal_monomial_of_no_bad_pairs F hX hJ0i hJ1i hJ0 hJ1 hB'
    refine ⟨towerNil X π, ?_, ?_, ?_⟩
    · unfold BlowupTower.ConditionAlpha
      intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro S hS
      change S ∈ X at hS
      have E := pullback_addIdeal_of_mem' F hX.is_variety J0 J1 hS
      obtain ⟨⟨g, hg⟩, hm⟩ := hsum S hS
      refine ⟨⟨g, ?_⟩, ?_⟩
      · rw [E]
        exact hg
      · change _root_.Desingularization.LogRegularModels.IsMonomialIdeal π _ S
        unfold _root_.Desingularization.LogRegularModels.IsMonomialIdeal at hm ⊢
        rw [E]
        exact hm

end

end Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs

namespace Desingularization.WeakFactorization.MonomialTowers
open Desingularization.SemistableReduction.BallPresentations

universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem monomial_pair_principalization_of_charts (hP : PermissibleBlowup k) (hCC : CoordinateChart' k) : MonomialPairPrincipalizable k := by
  intro K _ _ X π J0 J1 hX hJ0i hJ1i hJ0 hJ1
  exact MonomialIdealPairs.exists_tower_principalizing_pair
    (MonomialIdealPairs.birational_algebra_facts k) hP hCC _ X π J0 J1 rfl hX hJ0i hJ1i hJ0 hJ1

end Desingularization.WeakFactorization.MonomialTowers
