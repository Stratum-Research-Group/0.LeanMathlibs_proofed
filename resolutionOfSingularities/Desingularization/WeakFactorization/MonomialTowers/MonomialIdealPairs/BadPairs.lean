import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.LexMeasure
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

noncomputable def exponentDifference (π J0 J1 : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Subalgebra k K) : ℤ := exponent π J0 ξ - exponent π J1 ξ

def badPairs (X : _root_.Desingularization.LogRegularModels.Model k K) (π J0 J1 : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Set (Subalgebra k K × Subalgebra k K) :=
  {p | p.1 ∈ boundaryComponents X π ∧ p.2 ∈ boundaryComponents X π ∧ (∃ R ∈ X, R ≤ p.1 ∧ R ≤ p.2) ∧ 0 < exponentDifference π J0 J1 p.1 ∧
    exponentDifference π J0 J1 p.2 < 0}

noncomputable def pairExponentProduct (π J0 J1 : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (p : Subalgebra k K × Subalgebra k K) : ℕ :=
  (exponentDifference π J0 J1 p.1 * -exponentDifference π J0 J1 p.2).toNat

noncomputable def badPairMeasure (X : _root_.Desingularization.LogRegularModels.Model k K) (π J0 J1 : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : ℕ ×ₗ ℕ := lexMeasure (badPairs X π J0 J1) (pairExponentProduct π J0 J1)

private theorem spanIn_union_spanIn_of_div_mem {R : Subalgebra k K} {a b : K} (ha : a ≠ 0) (h : b / a ∈ R) :
    _root_.Desingularization.LogRegularModels.spanIn R
        (_root_.Desingularization.LogRegularModels.spanIn R {a} ∪ _root_.Desingularization.LogRegularModels.spanIn R {b}) =
      _root_.Desingularization.LogRegularModels.spanIn R {a} := by
  have hb : b ∈ (Submodule.span R {a} : Submodule R K) := by
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨b / a, h⟩, div_mul_cancel₀ b ha⟩
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq,
    sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)]

theorem spanIn_union_of_mem {R : Subalgebra k K} {a b : K} (h : a ∈ _root_.Desingularization.LogRegularModels.spanIn R {b}) :
    _root_.Desingularization.LogRegularModels.spanIn R ({a} ∪ {b}) = _root_.Desingularization.LogRegularModels.spanIn R {b} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at h ⊢
  rw [Submodule.span_union, sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)]

theorem isMonomialIdeal_of_generator {π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {g : K} (hg : g ∈ _root_.Desingularization.LogRegularModels.monomials π R) (hJ : J R = _root_.Desingularization.LogRegularModels.spanIn R {g}) :
    _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J R := by
  unfold _root_.Desingularization.LogRegularModels.IsMonomialIdeal
  rw [hJ]
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x rfl
    exact Submodule.subset_span ⟨Submodule.subset_span (Set.mem_singleton _), hg⟩
  · rw [Submodule.span_le]
    exact fun x hx => hx.1

variable [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k)
include F

theorem badPairs_finite {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (J0 J1 : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : (badPairs X π J0 J1).Finite := by
  exact ((boundaryComponents_finite F hX).prod (boundaryComponents_finite F hX)).subset
    (fun p hp => ⟨hp.1, hp.2.1⟩)

theorem div_mem_of_ord_le {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X) {m m' : K}
    (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π R) (hm' : m' ∈ _root_.Desingularization.LogRegularModels.monomials π R)
    (hle : ∀ ξ ∈ boundaryComponents X π, R ≤ ξ → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ m ≤ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ m') : m' / m ∈ R := by
  have hdiv := F.local_toric_structure.div K X π X (isGoodModelOver_self F hX) R hR m
    (by rw [monomials_congr (pullback_self F hX hR)]; exact hm) m'
    (by rw [monomials_congr (pullback_self F hX hR)]; exact hm')
  refine hdiv.mpr ?_
  intro ξ hξ
  obtain ⟨hξX, hRξ, hξc⟩ := hξ
  have hpξ := pullback_self F hX hξX
  rw [ord_congr hpξ, ord_congr hpξ]
  exact hle ξ ⟨hξX, (isBoundaryComponent_congr hpξ).mp hξc⟩ hRξ

theorem sum_principal_monomial_of_no_bad_pairs {X : _root_.Desingularization.LogRegularModels.Model k K} {π J0 J1 : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hJ0i : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J0) (hJ1i : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J1)
    (hJ0 : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J0 R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J0 R) (hJ1 : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J1 R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J1 R)
    (hB : badPairs X π J0 J1 = ∅) :
    ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal J0 J1) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal J0 J1) R := by
  intro R hR
  obtain ⟨g0, hg0, hJ0R⟩ := exists_monomial_generator F hX hJ0i hR (hJ0 R hR).1 (hJ0 R hR).2
  obtain ⟨g1, hg1, hJ1R⟩ := exists_monomial_generator F hX hJ1i hR (hJ1 R hR).1 (hJ1 R hR).2
  have he0 : ∀ ξ ∈ boundaryComponents X π, R ≤ ξ →
      exponent π J0 ξ = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ g0 :=
    fun ξ hξ hRξ => exponent_eq_ord_of_generator F hX hJ0i hR hg0 hJ0R hξ hRξ
  have he1 : ∀ ξ ∈ boundaryComponents X π, R ≤ ξ →
      exponent π J1 ξ = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ g1 :=
    fun ξ hξ hRξ => exponent_eq_ord_of_generator F hX hJ1i hR hg1 hJ1R hξ hRξ
  have key : g1 / g0 ∈ R ∨ g0 / g1 ∈ R := by
    by_cases h : ∀ ξ ∈ boundaryComponents X π, R ≤ ξ →
        Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ g0 ≤
          Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ g1
    · exact Or.inl (div_mem_of_ord_le F hX hR hg0 hg1 h)
    · right
      push Not at h
      obtain ⟨ξ1, hξ1, hRξ1, hlt1⟩ := h
      apply div_mem_of_ord_le F hX hR hg1 hg0
      intro ξ2 hξ2 hRξ2
      by_contra hlt2
      push Not at hlt2
      have d1 : 0 < exponentDifference π J0 J1 ξ1 := by
        unfold exponentDifference
        rw [he0 ξ1 hξ1 hRξ1, he1 ξ1 hξ1 hRξ1]
        linarith
      have d2 : exponentDifference π J0 J1 ξ2 < 0 := by
        unfold exponentDifference
        rw [he0 ξ2 hξ2 hRξ2, he1 ξ2 hξ2 hRξ2]
        linarith
      have hmem : (ξ1, ξ2) ∈ badPairs X π J0 J1 := ⟨hξ1, hξ2, ⟨R, hR, hRξ1, hRξ2⟩, d1, d2⟩
      simp [hB] at hmem
  have hg0ne : g0 ≠ 0 := hg0.2.1
  have hg1ne : g1 ≠ 0 := hg1.2.1
  rcases key with h | h
  · have hadd : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal J0 J1 R =
        _root_.Desingularization.LogRegularModels.spanIn R {g0} := by
      show _root_.Desingularization.LogRegularModels.spanIn R (J0 R ∪ J1 R) = _
      rw [hJ0R, hJ1R]
      exact spanIn_union_spanIn_of_div_mem hg0ne h
    exact ⟨⟨g0, hadd⟩, isMonomialIdeal_of_generator hg0 hadd⟩
  · have hadd : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal J0 J1 R =
        _root_.Desingularization.LogRegularModels.spanIn R {g1} := by
      show _root_.Desingularization.LogRegularModels.spanIn R (J0 R ∪ J1 R) = _
      rw [hJ0R, hJ1R, Set.union_comm]
      exact spanIn_union_spanIn_of_div_mem hg1ne h
    exact ⟨⟨g1, hadd⟩, isMonomialIdeal_of_generator hg1 hadd⟩

end
end Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
