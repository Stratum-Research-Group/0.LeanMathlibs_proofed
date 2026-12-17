import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.CenterConditions
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.LogLaurentMonomials
import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.PointsAndSubspaces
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
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomial_add {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (a b : Fin C.r → ℕ) :
    monomial C (a + b) = monomial C a * monomial C b := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomial_ne_zero {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (a : Fin C.r → ℕ) : monomial C a ≠ 0 := by
  simp only [monomial]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (C.e j).ne_zero

theorem monomial_split {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) {a b : Fin C.r → ℕ} (h : a ≤ b) :
    monomial C b = monomial C a * monomial C (b - a) := by
  rw [← monomial_add]
  refine congrArg (monomial C) ?_
  funext j
  simp only [Pi.add_apply, Pi.sub_apply]
  have hj : a j ≤ b j := h j
  omega

theorem monomial_mem {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C) (a : Fin C.r → ℕ) :
    monomial C a ∈ R := by
  by_cases ha : a = 0
  · subst ha
    simp only [monomial, Pi.zero_apply, pow_zero, Finset.prod_const_one]
    exact one_mem R
  · have hQ : (fun j => (a j : ℤ)) ∈ C.Q := (hC _).2 fun j => Int.natCast_nonneg _
    have hne : (fun j => (a j : ℤ)) ≠ 0 := by
      intro h0
      apply ha
      funext j
      have := congrFun h0 j
      simpa using this
    have hmem : monomial C a ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]
      refine Submodule.subset_span (Or.inl ⟨_, hQ, hne, ?_⟩)
      simp [monomial, Units.coe_prod, zpow_natCast]
    exact hmem.1

theorem laurentMonomial_zero {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) : TowerComposition.logLaurentMonomial C 0 = 1 := by
  simp [TowerComposition.logLaurentMonomial]

theorem laurentMonomial_neg {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (b : Fin C.r → ℤ) :
    TowerComposition.logLaurentMonomial C (-b) = (TowerComposition.logLaurentMonomial C b)⁻¹ := by
  simp [TowerComposition.logLaurentMonomial, zpow_neg, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val]

private theorem isUnitIn_one_aux {Z : Subalgebra k K} : _root_.Desingularization.LogRegularModels.IsUnitIn Z 1 :=
  ⟨one_mem Z, one_ne_zero, by rw [inv_one]; exact one_mem Z⟩

private theorem isUnitIn_mul_aux {Z : Subalgebra k K} {x y : K} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn Z x)
    (hy : _root_.Desingularization.LogRegularModels.IsUnitIn Z y) : _root_.Desingularization.LogRegularModels.IsUnitIn Z (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_zpow {Z : Subalgebra k K} {x : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn Z x) (n : ℤ) : _root_.Desingularization.LogRegularModels.IsUnitIn Z (x ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    refine ⟨pow_mem h.1 m, pow_ne_zero m h.2.1, ?_⟩
    rw [← inv_pow]
    exact pow_mem h.2.2 m
  · rw [zpow_neg, zpow_natCast]
    refine ⟨?_, inv_ne_zero (pow_ne_zero m h.2.1), ?_⟩
    · rw [← inv_pow]
      exact pow_mem h.2.2 m
    · rw [inv_inv]
      exact pow_mem h.1 m

theorem isUnitIn_laurentMonomial {R Z : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (d : Fin C.r → ℤ)
    (h : ∀ j, d j ≠ 0 → _root_.Desingularization.LogRegularModels.IsUnitIn Z (C.e j : K)) : _root_.Desingularization.LogRegularModels.IsUnitIn Z (TowerComposition.logLaurentMonomial C d) := by
  simp only [TowerComposition.logLaurentMonomial, Units.coe_prod]
  refine Finset.prod_induction _ (_root_.Desingularization.LogRegularModels.IsUnitIn Z) (fun _ _ => isUnitIn_mul_aux) isUnitIn_one_aux ?_
  intro j _
  by_cases hd : d j = 0
  · rw [hd, zpow_zero, Units.val_one]
    exact isUnitIn_one_aux
  · rw [Units.val_zpow_eq_zpow_val]
    exact isUnitIn_zpow (h j hd) _

theorem exponent_le_of_monomial_mem_spanIn (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k) {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (hE : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R) (hC : SncCoordinates C) {b c : Fin C.r → ℕ} (h : monomial C b ∈ _root_.Desingularization.LogRegularModels.spanIn R {monomial C c}) : c ≤ b := by
  rw [Pi.le_def]
  intro i
  by_contra hi
  push Not at hi
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
  rw [Subalgebra.smul_def] at hr
  have hEmem : ∀ j, (C.e j : K) ∈ R := fun j => ((hS.mem C hE hC).1 j).1
  have hEi0 : (C.e i : K) ≠ 0 := (C.e i).ne_zero
  obtain ⟨ξ, -, hcl, hunit, -, -⟩ := hS.face C hE hC {i} ∅
  obtain ⟨u, hu_def⟩ : ∃ u, u = ∏ j ∈ Finset.univ.erase i, (C.e j : K) ^ b j := ⟨_, rfl⟩
  obtain ⟨u', hu'_def⟩ : ∃ u', u' = ∏ j ∈ Finset.univ.erase i, (C.e j : K) ^ c j := ⟨_, rfl⟩
  have hb : monomial C b = (C.e i : K) ^ b i * u := by
    rw [hu_def]
    exact (Finset.mul_prod_erase _ (fun j => (C.e j : K) ^ b j) (Finset.mem_univ i)).symm
  have hc : monomial C c = (C.e i : K) ^ c i * u' := by
    rw [hu'_def]
    exact (Finset.mul_prod_erase _ (fun j => (C.e j : K) ^ c j) (Finset.mem_univ i)).symm
  obtain ⟨m, hm⟩ : ∃ m, c i = b i + (m + 1) := ⟨c i - b i - 1, by omega⟩
  have hu : u = (C.e i : K) * ((r : K) * (C.e i : K) ^ m * u') := by
    have h2 : (C.e i : K) ^ b i * u =
        (C.e i : K) ^ b i * ((C.e i : K) * ((r : K) * (C.e i : K) ^ m * u')) := by
      rw [← hb, ← hr, hc, hm, pow_add, pow_succ]
      ring
    exact mul_left_cancel₀ (pow_ne_zero _ hEi0) h2
  have hu'R : u' ∈ R := by
    rw [hu'_def]
    exact Subalgebra.prod_mem _ fun j _ => pow_mem (hEmem j) _
  have huspan : u ∈ _root_.Desingularization.LogRegularModels.spanIn R
      ((fun j => (C.e j : K)) '' ↑({i} : Finset (Fin C.r)) ∪ C.y '' ↑(∅ : Finset (Fin C.c))) := by
    simp only [Finset.coe_singleton, Set.image_singleton, Finset.coe_empty, Set.image_empty, Set.union_empty]
    refine Submodule.mem_span_singleton.mpr
      ⟨⟨(r : K) * (C.e i : K) ^ m * u', mul_mem (mul_mem r.2 (pow_mem (hEmem i) m)) hu'R⟩, ?_⟩
    rw [Subalgebra.smul_def, hu]
    show (r : K) * (C.e i : K) ^ m * u' * (C.e i : K) = _
    ring
  rw [← hcl] at huspan
  have huunit : _root_.Desingularization.LogRegularModels.IsUnitIn ξ u := by
    rw [hu_def]
    refine Finset.prod_induction _ (_root_.Desingularization.LogRegularModels.IsUnitIn ξ) (fun _ _ => isUnitIn_mul_aux) isUnitIn_one_aux ?_
    intro j hj
    have hji : j ∉ ({i} : Finset (Fin C.r)) := by simpa using Finset.ne_of_mem_erase hj
    have := isUnitIn_zpow (hunit j hji) (b j : ℤ)
    rwa [zpow_natCast] at this
  by_cases hRξ : R ≤ ξ
  · exact (huspan.2 hRξ).2 huunit
  · have h1 : (1 : K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R :=
      ⟨one_mem R, fun h' => absurd h' hRξ⟩
    rw [hcl] at h1
    simp only [Finset.coe_singleton, Set.image_singleton, Finset.coe_empty, Set.image_empty, Set.union_empty] at h1
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h1
    rw [Subalgebra.smul_def] at hs
    apply ((hS.mem C hE hC).1 i).2
    refine ⟨hEmem i, hEi0, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left hs]
    exact s.2

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem subset_monomialHull (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : II R ⊆ monomialHull π II R := by
  intro x hx
  simp only [monomialHull, Set.mem_iInter]
  intro S hS
  exact hS.2 hx

theorem monomialHull_subset {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {g : K} (hg : g ∈ _root_.Desingularization.LogRegularModels.monomials π R) (h : II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R {g}) :
    monomialHull π II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R {g} := by
  intro x hx
  simp only [monomialHull, Set.mem_iInter] at hx
  exact hx {g} ⟨Set.singleton_subset_iff.mpr hg, h⟩

end

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
