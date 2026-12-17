import Desingularization.WeakFactorization.Principalization.IntrinsicExponents.ExponentBounds
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.MonomialHullPresentation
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
namespace Desingularization.WeakFactorization.Principalization.IntrinsicExponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    r * x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  have h := Submodule.smul_mem (Submodule.span (↥R) S) (⟨r, hr⟩ : R) hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at h

theorem spanIn_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T := by
  intro x hx
  exact (Submodule.span_le.mpr h) hx

theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (h : x ∈ S) : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  exact Submodule.subset_span h

variable {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)

theorem monomial_add (a b : Fin C.r → ℕ) : monomial C (a + b) = monomial C a * monomial C b := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomial_ne_zero (a : Fin C.r → ℕ) : monomial C a ≠ 0 := by
  simp only [monomial]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (C.e i).ne_zero

theorem monomial_zero : monomial C 0 = 1 := by
  simp [monomial]

theorem monomial_single_one (i : Fin C.r) : monomial C (Pi.single i 1) = ((C.e i : Kˣ) : K) := by
  simp only [monomial]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp

theorem monomial_mem (hC : SncCoordinates C) (a : Fin C.r → ℕ) : monomial C a ∈ R := by
  have he : ∀ i, ((C.e i : Kˣ) : K) ∈ R := by
    intro i
    have hmem : ((C.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]
      apply Submodule.subset_span
      refine Or.inl ⟨Pi.single i 1, (hC _).mpr (fun j => ?_), ?_, ?_⟩
      · by_cases h : j = i
        · rw [h, Pi.single_eq_same]; norm_num
        · simp [Pi.single_apply, h]
      · intro h0
        have := congrFun h0 i
        simp at this
      · rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
        simp
    exact hmem.1
  simp only [monomial]
  exact Subalgebra.prod_mem R fun i _ => Subalgebra.pow_mem R (he i) _

theorem monomial_eq_mul_sub {m b : Fin C.r → ℕ} (h : m ≤ b) : monomial C b = monomial C m * monomial C (b - m) := by
  conv_lhs => rw [← add_tsub_cancel_of_le h]
  exact monomial_add C m (b - m)

theorem monomial_mem_spanIn_exponentGenerators (hC : SncCoordinates C) {a : Fin C.r → ℕ} (ha : a ≠ 0) :
    monomial C a ∈ _root_.Desingularization.LogRegularModels.spanIn R (Set.range fun i => ((C.e i : Kˣ) : K)) := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hne
    push Not at hne
    exact ha (funext hne)
  have hle : Pi.single i 1 ≤ a := by
    intro j
    by_cases hj : j = i
    · rw [hj]; simpa using Nat.one_le_iff_ne_zero.mpr hi
    · simp [Pi.single_apply, hj]
  rw [monomial_eq_mul_sub C hle, monomial_single_one C i, mul_comm]
  exact mul_mem_spanIn (monomial_mem C hC _) (mem_spanIn_of_mem ⟨i, rfl⟩)

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

def allExponents {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Set (Fin P.coordinates.r → ℕ) := P.initialSize ∪ ⋃ j, P.size j

def exponentGeneratorSpan {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Set K :=
  _root_.Desingularization.LogRegularModels.spanIn R (Set.range fun i => ((P.coordinates.e i : Kˣ) : K))

def centerSpan {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Set K :=
  _root_.Desingularization.LogRegularModels.spanIn R (Set.range (fun i => ((P.coordinates.e i : Kˣ) : K)) ∪ (fun j => P.coordinates.y (P.unit j)) '' hullIndices P)

theorem snc_log_coord_properties : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k := by
  exact Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts.snc_log_coordinates
    (Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.birational_algebra_facts k)

theorem mem_allExponents_of_mem {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) {j : Fin P.coefficient'} {b : Fin P.coordinates.r → ℕ}
    (h : b ∈ P.size j) : b ∈ allExponents P := by
  exact Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)

theorem monomialHull_eq_spanIn {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P : LogMonomialPresentation π II R) : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' allExponents P) := by
  exact Desingularization.WeakFactorization.MonomialTowers.TowerComposition.monomialHull_eq_span_presentation K X π II R P hX hR

theorem subset_monomialHull {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P : LogMonomialPresentation π II R) : II R ⊆ monomialHull π II R := by
  intro f hf
  rw [monomialHull, Set.mem_iInter₂]
  exact fun S hS => hS.2 hf

theorem exists_minimal_generator {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P : LogMonomialPresentation π II R) (hM : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R) :
    ∃ m ∈ allExponents P, monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates m} ∧ ∀ b ∈ allExponents P, m ≤ b := by
  have hpt := (isPoint_of_mem_snc_model hX hR).1
  have hloc := ((_root_.Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k).pt hpt).1
  have hH := monomialHull_eq_spanIn hX hR P
  obtain ⟨g, hg⟩ := hM
  obtain ⟨a0, ha0⟩ := P.nondegenerate
  have hmon0 : monomial P.coordinates a0 ∈ monomialHull π II R := by
    rw [hH]
    exact mem_spanIn_of_mem ⟨a0, ha0, rfl⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hg] at hmon0
    exact monomial_ne_zero _ a0 (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.eq_zero_of_mem_spanIn_zero hmon0)
  obtain ⟨t, ⟨m, hm, rfl⟩, _, htg⟩ :=
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_generator_mem_of_spanIn_eq_singleton k hloc hg0 (hH.symm.trans hg)
  refine ⟨m, hm, hH.trans htg, fun b hb => ?_⟩
  have hb' : monomial P.coordinates b ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' {m}) := by
    rw [Set.image_singleton, ← htg]
    exact mem_spanIn_of_mem ⟨b, hb, rfl⟩
  obtain ⟨b', hb'm, hle⟩ := exists_exponent_le_of_mem_spanIn_monomials hpt P.coordinates P.snc {m} b hb'
  rw [Set.mem_singleton_iff] at hb'm
  exact hb'm ▸ hle

theorem mem_active_iff {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P : LogMonomialPresentation π II R) {m : Fin P.coordinates.r → ℕ} (hgen : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates m})
    (hmin : ∀ b ∈ allExponents P, m ≤ b) (j : Fin P.coefficient') : j ∈ hullIndices P ↔ m ∈ P.size j := by
  have hpt := (isPoint_of_mem_snc_model hX hR).1
  show _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R ↔ m ∈ P.size j
  rw [hgen]
  constructor
  · intro h
    have hm : monomial P.coordinates m ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) := by
      rw [h]
      exact mem_spanIn_of_mem (Set.mem_singleton _)
    obtain ⟨b, hb, hbm⟩ := exists_exponent_le_of_mem_spanIn_monomials hpt P.coordinates P.snc _ m hm
    have hbm' : b = m := le_antisymm hbm (hmin b (mem_allExponents_of_mem P hb))
    exact hbm' ▸ hb
  · intro hmj
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn
      rintro _ ⟨b, hb, rfl⟩
      rw [monomial_eq_mul_sub P.coordinates (hmin b (mem_allExponents_of_mem P hb)), mul_comm]
      exact mul_mem_spanIn (monomial_mem P.coordinates P.snc _) (mem_spanIn_of_mem (Set.mem_singleton _))
    · apply spanIn_subset_spanIn
      rintro _ rfl
      exact mem_spanIn_of_mem ⟨m, hmj, rfl⟩

theorem minimal_exponent_notMem_zeroPart {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P : LogMonomialPresentation π II R) {m : Fin P.coordinates.r → ℕ} (hgen : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates m})
    (hne : II R ≠ monomialHull π II R) : m ∉ P.initialSize := by
  intro hm
  apply hne
  apply Set.Subset.antisymm (subset_monomialHull hX hR P)
  rw [hgen, P.presentation_eq]
  apply spanIn_subset_spanIn
  rintro _ rfl
  exact mem_spanIn_of_mem (Or.inl ⟨m, hm, rfl⟩)

theorem exists_eq_monomial_mul_mem_centerSpan {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P : LogMonomialPresentation π II R) {m : Fin P.coordinates.r → ℕ} (hgen : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates m})
    (hmin : ∀ b ∈ allExponents P, m ≤ b) (hne : II R ≠ monomialHull π II R) :
    ∀ f ∈ II R, ∃ h ∈ centerSpan P, f = monomial P.coordinates m * h := by
  have hmnot := minimal_exponent_notMem_zeroPart hX hR P hgen hne
  have hy : ∀ l, P.coordinates.y l ∈ R := fun l => by
    have h : P.coordinates.y l ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [P.coordinates.maxl]
      exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
    exact h.1
  have hgenE : ∀ a, a ≠ 0 → monomial P.coordinates a ∈ centerSpan P := fun a ha =>
    spanIn_subset_spanIn (fun x hx => mem_spanIn_of_mem (Or.inl hx))
      (monomial_mem_spanIn_exponentGenerators P.coordinates P.snc ha)
  have key : ∀ x ∈ monomial P.coordinates '' P.initialSize ∪
      ⋃ j, (fun a => monomial P.coordinates a * P.coordinates.y (P.unit j)) '' P.size j,
      ∃ h ∈ centerSpan P, x = monomial P.coordinates m * h := by
    rintro x (⟨a, ha, rfl⟩ | hx)
    · have hma : m ≤ a := hmin a (Set.mem_union_left _ ha)
      have hne' : a - m ≠ 0 := by
        intro h0
        apply hmnot
        have ham : a = m := le_antisymm (tsub_eq_zero_iff_le.mp h0) hma
        exact ham ▸ ha
      exact ⟨monomial P.coordinates (a - m), hgenE _ hne', monomial_eq_mul_sub P.coordinates hma⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      obtain ⟨a, ha, rfl⟩ := hj
      have hma : m ≤ a := hmin a (mem_allExponents_of_mem P ha)
      refine ⟨monomial P.coordinates (a - m) * P.coordinates.y (P.unit j), ?_, ?_⟩
      · by_cases ham : a = m
        · rw [ham, tsub_self, monomial_zero, one_mul]
          have hj' : j ∈ hullIndices P := (mem_active_iff hX hR P hgen hmin j).mpr (ham ▸ ha)
          exact mem_spanIn_of_mem (Or.inr ⟨j, hj', rfl⟩)
        · have hne' : a - m ≠ 0 := fun h0 => ham (le_antisymm (tsub_eq_zero_iff_le.mp h0) hma)
          rw [mul_comm]
          exact mul_mem_spanIn (hy _) (hgenE _ hne')
      · show monomial P.coordinates a * P.coordinates.y (P.unit j) = _
        rw [monomial_eq_mul_sub P.coordinates hma, mul_assoc]
  intro f hf
  rw [P.presentation_eq] at hf
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact key x hx
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨h1, h1m, e1⟩ := hx
    obtain ⟨h2, h2m, e2⟩ := hy
    exact ⟨h1 + h2, Submodule.add_mem _ h1m h2m, by rw [e1, e2, mul_add]⟩
  | smul r x _ hx =>
    obtain ⟨h1, h1m, e1⟩ := hx
    exact ⟨r * h1, mul_mem_spanIn r.2 h1m, by rw [e1, Subalgebra.smul_def, smul_eq_mul]; ring⟩

private theorem ratio_aux1 {x m1 m2 E1 E2 : K} (hm2 : m2 = x * m1) (hx : x ≠ 0) (hm1 : m1 ≠ 0)
    (hE1 : E1 ≠ 0) (hE2 : E2 ≠ 0) : x * (m1 / E1) * (m2 / E2)⁻¹ * E1 = E2 := by
  subst hm2
  field_simp
  try ring

private theorem ratio_aux2 {x m1 m2 E1 E2 Ec : K} (hm2 : m2 = x * m1) (hE2 : E2 = E1 * Ec) (hm1 : m1 ≠ 0)
    (hE1 : E1 ≠ 0) (hEc : Ec ≠ 0) : x = m2 / E2 * (m1 / E1)⁻¹ * Ec := by
  subst hm2
  subst hE2
  field_simp
  try ring

private theorem isUnitIn_of_eq_mul_inv {R : Subalgebra k K} {x w1 w2 : K} (hx : x = w2 * w1⁻¹) (hxR : x ∈ R)
    (hx0 : x ≠ 0) (h1 : w1 ∈ R) (h2 : w2⁻¹ ∈ R) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  refine ⟨hxR, hx0, ?_⟩
  rw [hx, mul_inv, inv_inv]
  exact R.mul_mem h2 h1

private theorem e_mem_spanIn_range_of_presentations {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π)
    {R : Subalgebra k K} (hR : R ∈ X) (P P' : LogMonomialPresentation π II R) (j : Fin P'.coordinates.r) :
    ((P'.coordinates.e j : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R (Set.range fun i => ((P.coordinates.e i : Kˣ) : K)) := by
  obtain ⟨hpt, hess⟩ := isPoint_of_mem_snc_model hX hR
  have hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k :=
    snc_log_coord_properties
  have hπR : π R ⊆ R :=
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.subset_of_isIdeal hX.is_variety hX.is_ideal hR
  have hmemC' := hS.mem P'.coordinates hess P'.snc
  have hej : ((P'.coordinates.e j : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := hmemC'.1 j
  have hej0 : ((P'.coordinates.e j : Kˣ) : K) ≠ 0 := (P'.coordinates.e j).ne_zero
  have hm1 : monomial P'.coordinates 1 = ∏ i, ((P'.coordinates.e i : Kˣ) : K) := by
    simp [monomial]
  have hπ1 : π R ⊆ _root_.Desingularization.LogRegularModels.radical R {monomial P'.coordinates 1} := by
    intro f hf
    have h1 : f ∈ _root_.Desingularization.LogRegularModels.radical R (π R) :=
      ⟨hπR hf, 1, by rw [pow_one]; exact mem_spanIn_of_mem hf⟩
    rw [hmemC'.2.2.2.2, ← hm1] at h1
    exact h1
  have hle2 : (1 + Pi.single j 1 : Fin P'.coordinates.r → ℕ) ≤ 1 + 1 := by
    intro i
    by_cases h : i = j
    · rw [h]; simp
    · simp [Pi.single_apply, h]
  have hm2 : monomial P'.coordinates (1 + Pi.single j 1) =
      ((P'.coordinates.e j : Kˣ) : K) * monomial P'.coordinates 1 := by
    rw [monomial_add, monomial_single_one]
    exact mul_comm _ _
  have hsq : monomial P'.coordinates 1 ^ 2 ∈ _root_.Desingularization.LogRegularModels.spanIn R {monomial P'.coordinates (1 + Pi.single j 1)} := by
    rw [_root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.mem_spanIn_singleton_iff]
    refine ⟨⟨monomial P'.coordinates ((1 + 1) - (1 + Pi.single j 1)), monomial_mem _ P'.snc _⟩, ?_⟩
    show monomial P'.coordinates ((1 + 1) - (1 + Pi.single j 1)) * monomial P'.coordinates (1 + Pi.single j 1) =
      monomial P'.coordinates 1 ^ 2
    rw [mul_comm, ← monomial_eq_mul_sub _ hle2, monomial_add, sq]
  have hπ2 : π R ⊆ _root_.Desingularization.LogRegularModels.radical R {monomial P'.coordinates (1 + Pi.single j 1)} :=
    hπ1.trans (Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.radical_subset_of_pow_mem_spanIn
      2 (monomial_mem _ P'.snc _) hsq)
  obtain ⟨a1, ha1⟩ := hS.mono P.coordinates hess P.snc _ (monomial_mem _ P'.snc 1) (monomial_ne_zero _ _) hπ1
  obtain ⟨a2, ha2⟩ := hS.mono P.coordinates hess P.snc _ (monomial_mem _ P'.snc (1 + Pi.single j 1))
    (monomial_ne_zero _ _) hπ2
  have hw1 : _root_.Desingularization.LogRegularModels.IsUnitIn R (monomial P'.coordinates 1 / monomial P.coordinates a1) := ha1
  have hw2 : _root_.Desingularization.LogRegularModels.IsUnitIn R (monomial P'.coordinates (1 + Pi.single j 1) / monomial P.coordinates a2) := ha2
  have hA : monomial P.coordinates a2 ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' {a1}) := by
    rw [Set.image_singleton, _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.mem_spanIn_singleton_iff]
    refine ⟨⟨((P'.coordinates.e j : Kˣ) : K) * (monomial P'.coordinates 1 / monomial P.coordinates a1) *
      (monomial P'.coordinates (1 + Pi.single j 1) / monomial P.coordinates a2)⁻¹,
      R.mul_mem (R.mul_mem hej.1 hw1.1) hw2.2.2⟩, ?_⟩
    exact ratio_aux1 hm2 hej0 (monomial_ne_zero _ _) (monomial_ne_zero _ _) (monomial_ne_zero _ _)
  obtain ⟨b, hb, hble⟩ := exists_exponent_le_of_mem_spanIn_monomials hpt P.coordinates P.snc {a1} a2 hA
  rw [Set.mem_singleton_iff] at hb
  subst hb
  have hx := ratio_aux2 hm2 (monomial_eq_mul_sub P.coordinates hble) (monomial_ne_zero _ _) (monomial_ne_zero _ _)
    (monomial_ne_zero _ _)
  have hc : a2 - b ≠ 0 := by
    intro h0
    apply hej.2
    refine isUnitIn_of_eq_mul_inv ?_ hej.1 hej0 hw1.1 hw2.2.2
    rw [hx, h0, monomial_zero, mul_one]
  rw [hx]
  exact mul_mem_spanIn (R.mul_mem hw2.1 hw1.2.2) (monomial_mem_spanIn_exponentGenerators P.coordinates P.snc hc)

theorem exponentGeneratorSpan_subset {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P P' : LogMonomialPresentation π II R) : exponentGeneratorSpan P ⊆ exponentGeneratorSpan P' := by
  unfold exponentGeneratorSpan
  apply spanIn_subset_spanIn
  rintro _ ⟨i, rfl⟩
  exact e_mem_spanIn_range_of_presentations hX hR P' P i

theorem centerSpan_subset {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P P' : LogMonomialPresentation π II R) (hM : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R) (hne : II R ≠ monomialHull π II R) : centerSpan P ⊆ centerSpan P' := by
  obtain ⟨m, _, hgen, hmin⟩ := exists_minimal_generator hX hR P hM
  obtain ⟨m', _, hgen', hmin'⟩ := exists_minimal_generator hX hR P' hM
  unfold centerSpan
  apply spanIn_subset_spanIn
  rintro x (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
  · exact spanIn_subset_spanIn (fun z hz => mem_spanIn_of_mem (Or.inl hz))
      (e_mem_spanIn_range_of_presentations hX hR P' P i)
  · have hmj : m ∈ P.size j := (mem_active_iff hX hR P hgen hmin j).mp hj
    have hf : monomial P.coordinates m * P.coordinates.y (P.unit j) ∈ II R := by
      rw [P.presentation_eq]
      exact mem_spanIn_of_mem (Or.inr (Set.mem_iUnion.mpr ⟨j, m, hmj, rfl⟩))
    obtain ⟨h, hh, hfh⟩ := exists_eq_monomial_mul_mem_centerSpan hX hR P' hgen' hmin' hne _ hf
    have hg'_in : monomial P'.coordinates m' ∈ _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates m} := by
      rw [← hgen, hgen']
      exact mem_spanIn_of_mem (Set.mem_singleton _)
    obtain ⟨r', hr'⟩ := _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.mem_spanIn_singleton_iff.mp hg'_in
    have hg0 : monomial P.coordinates m ≠ 0 := monomial_ne_zero _ _
    have hyr : P.coordinates.y (P.unit j) = ↑r' * h := by
      apply mul_left_cancel₀ hg0
      rw [hfh, ← hr']
      ring
    show P.coordinates.y (P.unit j) ∈ _
    rw [hyr]
    exact mul_mem_spanIn r'.2 hh

end
end Desingularization.WeakFactorization.Principalization.IntrinsicExponents
