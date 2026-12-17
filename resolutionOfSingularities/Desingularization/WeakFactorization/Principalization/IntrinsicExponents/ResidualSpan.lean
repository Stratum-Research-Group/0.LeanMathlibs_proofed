import Desingularization.WeakFactorization.Principalization.IntrinsicExponents.Spans
import Desingularization.SemistableReduction.SncBlowups.ResidueImageLocal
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

theorem derivation_monomial {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (D : Derivation k K K)
    (hDe : ∀ i, D ((C.e i : Kˣ) : K) = 0) (a : Fin C.r → ℕ) : D (monomial C a) = 0 := by
  show D (∏ i, ((C.e i : Kˣ) : K) ^ a i) = 0
  refine Finset.prod_induction _ (fun x => D x = 0) ?_ ?_ ?_
  · intro x y hx hy
    rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  · exact D.map_one_eq_zero
  · intro i _
    rw [Derivation.leibniz_pow, hDe i, smul_zero, smul_zero]

private theorem zero_mem_spanIn' {R : Subalgebra k K} {S : Set K} : (0 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  show (0 : K) ∈ Submodule.span (↥R) S
  exact Submodule.zero_mem _

private theorem add_mem_spanIn' {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S)
    (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : x + y ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  show x + y ∈ Submodule.span (↥R) S
  exact Submodule.add_mem _ hx hy

private theorem sub_mem_spanIn' {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S)
    (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : x - y ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  show x - y ∈ Submodule.span (↥R) S
  exact Submodule.sub_mem _ hx hy

private theorem sum_mem_spanIn' {R : Subalgebra k K} {S : Set K} {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, f i ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : ∑ i ∈ s, f i ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  show ∑ i ∈ s, f i ∈ Submodule.span (↥R) S
  exact Submodule.sum_mem _ h

private theorem mem_nonUnits_of' {R : Subalgebra k K} {x : K} (h1 : x ∈ R) (h2 : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x) :
    x ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  show x ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x
  exact ⟨h1, h2⟩

theorem derivation_mem_of_mem_spanIn {R : Subalgebra k K} (D : Derivation k K K) (hDR : ∀ g ∈ R, D g ∈ R) {G W : Set K}
    (hW : _root_.Desingularization.LogRegularModels.spanIn R W = W) (hG : ∀ g ∈ G, g ∈ W ∧ D g ∈ W) : ∀ f ∈ _root_.Desingularization.LogRegularModels.spanIn R G, f ∈ W ∧ D f ∈ W := by
  have hWm : ∀ x, x ∈ Submodule.span (↥R) W → x ∈ W := by
    intro x hx
    have hx' : x ∈ _root_.Desingularization.LogRegularModels.spanIn R W := hx
    rwa [hW] at hx'
  intro f hf
  have hf' : f ∈ Submodule.span (↥R) G := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero =>
    refine ⟨hWm 0 (Submodule.zero_mem _), ?_⟩
    rw [map_zero]
    exact hWm 0 (Submodule.zero_mem _)
  | add x y _ _ hx hy =>
    refine ⟨hWm _ (Submodule.add_mem _ (Submodule.subset_span hx.1) (Submodule.subset_span hy.1)), ?_⟩
    rw [map_add]
    exact hWm _ (Submodule.add_mem _ (Submodule.subset_span hx.2) (Submodule.subset_span hy.2))
  | smul r x _ hx =>
    refine ⟨hWm _ (Submodule.smul_mem _ r (Submodule.subset_span hx.1)), ?_⟩
    have h1 : (r : K) * D x ∈ Submodule.span (↥R) W := by
      have h := Submodule.smul_mem (Submodule.span (↥R) W) r (Submodule.subset_span hx.2)
      rwa [Subalgebra.smul_def, smul_eq_mul] at h
    have h2 : D (r : K) * x ∈ Submodule.span (↥R) W := by
      have h := Submodule.smul_mem (Submodule.span (↥R) W) (⟨D r, hDR r r.2⟩ : R) (Submodule.subset_span hx.1)
      rwa [Subalgebra.smul_def, smul_eq_mul] at h
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x]
    exact hWm _ (Submodule.add_mem _ h1 h2)

theorem spanIn_spanIn (R : Subalgebra k K) (G : Set K) : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R G) = _root_.Desingularization.LogRegularModels.spanIn R G := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem exists_parameter_derivation {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hess : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R) (hC : SncCoordinates C)
    (t0 : Fin C.c) : ∃ D : Derivation k K K, (∀ g ∈ R, D g ∈ R) ∧ (∀ i, D ((C.e i : Kˣ) : K) = 0) ∧
      ∀ t, D (C.y t) = if t = t0 then 1 else 0 := by
  obtain ⟨D, -, hD2, hD3, -⟩ := (snc_log_coord_properties (k := k)).coord C hess hC
  refine ⟨D (Fin.castAdd C.d (Fin.natAdd C.r t0)), hD2 _, ?_, ?_⟩
  · intro i
    have h3 := hD3 (Fin.castAdd C.d (Fin.natAdd C.r t0)) (Fin.castAdd C.d (Fin.castAdd C.c i))
    simp only [Fin.append_left] at h3
    rw [h3, if_neg]
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  · intro t
    have h3 := hD3 (Fin.castAdd C.d (Fin.natAdd C.r t0)) (Fin.castAdd C.d (Fin.natAdd C.r t))
    simp only [Fin.append_left, Fin.append_right] at h3
    rw [h3]
    by_cases h : t = t0
    · subst h
      simp
    · rw [if_neg, if_neg h]
      intro h'
      apply h
      have hv := congrArg Fin.val h'
      simp at hv
      first
        | exact hv.symm
        | exact Fin.ext (by omega)

theorem isUnitIn_one {R : Subalgebra k K} : _root_.Desingularization.LogRegularModels.IsUnitIn R (1 : K) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  refine ⟨R.one_mem, one_ne_zero, ?_⟩
  rw [inv_one]
  exact R.one_mem

theorem forall_mem_generators {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) {G : K → Prop}
    (h0 : ∀ b ∈ P.initialSize, G (monomial P.coordinates b)) (h1 : ∀ j, ∀ b ∈ P.size j, G (monomial P.coordinates b * P.coordinates.y (P.unit j))) :
    ∀ g ∈ monomial P.coordinates '' P.initialSize ∪ ⋃ j, (fun a => monomial P.coordinates a * P.coordinates.y (P.unit j)) '' P.size j, G g := by
  rintro g (⟨b, hb, rfl⟩ | hg)
  · exact h0 b hb
  · obtain ⟨j, b, hb, rfl⟩ := Set.mem_iUnion.mp hg
    exact h1 j b hb

def residualSpan {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Set K :=
  _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' residualExponents P ∪ Set.range P.coordinates.y)

theorem derivation_mem_residualSpan {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P' : LogMonomialPresentation π II R) (t0 : Fin P'.coordinates.c) (ht0 : t0 ∉ P'.unit '' hullIndices P') (D : Derivation k K K)
    (hDR : ∀ g ∈ R, D g ∈ R) (hDe : ∀ i, D ((P'.coordinates.e i : Kˣ) : K) = 0)
    (hDy : ∀ t, D (P'.coordinates.y t) = if t = t0 then 1 else 0) : ∀ f ∈ II R, f ∈ residualSpan P' ∧ D f ∈ residualSpan P' := by
  have hW : _root_.Desingularization.LogRegularModels.spanIn R (residualSpan P') = residualSpan P' := by
    unfold residualSpan
    exact spanIn_spanIn R _
  have hzero : (0 : K) ∈ residualSpan P' := zero_mem_spanIn'
  intro f hf
  rw [P'.presentation_eq] at hf
  refine derivation_mem_of_mem_spanIn D hDR hW ?_ f hf
  refine forall_mem_generators P' (G := fun g => g ∈ residualSpan P' ∧ D g ∈ residualSpan P') ?_ ?_
  · intro b hb
    refine ⟨mem_spanIn_of_mem (Or.inl ⟨b, Or.inl hb, rfl⟩), ?_⟩
    rw [derivation_monomial P'.coordinates D hDe b]
    exact hzero
  · intro j b hb
    refine ⟨mul_mem_spanIn (monomial_mem P'.coordinates P'.snc b) (mem_spanIn_of_mem (Or.inr ⟨_, rfl⟩)), ?_⟩
    rw [Derivation.leibniz, derivation_monomial P'.coordinates D hDe b, hDy, smul_zero, add_zero, smul_eq_mul]
    by_cases h : P'.unit j = t0
    · rw [if_pos h, mul_one]
      have hj : j ∉ hullIndices P' := fun hj => ht0 ⟨j, hj, h⟩
      have hres : b ∈ residualExponents P' := by
        simp only [residualExponents, Set.mem_union, Set.mem_iUnion]
        exact Or.inr ⟨j, hj, hb⟩
      exact mem_spanIn_of_mem (Or.inl ⟨b, hres, rfl⟩)
    · rw [if_neg h, mul_zero]
      exact hzero

theorem mul_monomial_mem_spanIn_residual {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P' : LogMonomialPresentation π II R) (a : Fin P'.coordinates.r → ℕ) (ha : monomial P'.coordinates a ∈ residualSpan P') {w : K} (hw : w ∈ R) :
    w * monomial P'.coordinates a ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial P'.coordinates '' residualExponents P') := by
  obtain ⟨b, hb, hba⟩ := exists_exponent_le_of_mem_model hX hR P'.coordinates P'.snc (residualExponents P') a ha
  have e : w * monomial P'.coordinates a = (w * monomial P'.coordinates (a - b)) * monomial P'.coordinates b := by
    rw [monomial_eq_mul_sub P'.coordinates hba]
    ring
  rw [e]
  exact mul_mem_spanIn (R.mul_mem hw (monomial_mem P'.coordinates P'.snc _)) (mem_spanIn_of_mem ⟨b, hb, rfl⟩)

theorem subset_residualSpan {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P' : LogMonomialPresentation π II R) : II R ⊆ residualSpan P' := by
  rw [P'.presentation_eq]
  unfold residualSpan
  apply spanIn_subset_spanIn
  refine forall_mem_generators P' (G := fun g => g ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial P'.coordinates '' residualExponents P' ∪ Set.range P'.coordinates.y)) ?_ ?_
  · intro b hb
    exact mem_spanIn_of_mem (Or.inl ⟨b, Or.inl hb, rfl⟩)
  · intro j b _
    exact mul_mem_spanIn (monomial_mem P'.coordinates P'.snc b) (mem_spanIn_of_mem (Or.inr ⟨_, rfl⟩))

theorem zero_mem_nonUnits {R : Subalgebra k K} : (0 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  show (0 : K) ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R 0
  exact ⟨R.zero_mem, fun h => h.2.1 rfl⟩

private theorem exists_coeffs_of_mem_spanIn' {R : Subalgebra k K} {r c : ℕ} (e : Fin r → K) (y : Fin c → K) (T : Set (Fin c)) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R (Set.range e ∪ y '' T)) :
    ∃ a : Fin r → K, ∃ b : Fin c → K, (∀ i, a i ∈ R) ∧ (∀ l, b l ∈ R) ∧ (∀ l, l ∉ T → b l = 0) ∧
      x = ∑ i, a i * e i + ∑ l, b l * y l := by
  classical
  have hx' : x ∈ Submodule.span (↥R) (Set.range e ∪ y '' T) := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x h =>
    rcases h with ⟨i0, rfl⟩ | ⟨l0, hl0, rfl⟩
    · refine ⟨fun i => if i = i0 then 1 else 0, fun _ => 0, fun i => ?_, fun _ => R.zero_mem, fun _ _ => rfl, ?_⟩
      · dsimp only
        split_ifs
        exacts [R.one_mem, R.zero_mem]
      · simp
    · refine ⟨fun _ => 0, fun l => if l = l0 then 1 else 0, fun _ => R.zero_mem, fun l => ?_, fun l hl => ?_, ?_⟩
      · dsimp only
        split_ifs
        exacts [R.one_mem, R.zero_mem]
      · show (if l = l0 then (1 : K) else 0) = 0
        rw [if_neg]
        rintro rfl
        exact hl hl0
      · simp
  | zero => exact ⟨fun _ => 0, fun _ => 0, fun _ => R.zero_mem, fun _ => R.zero_mem, fun _ _ => rfl, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a1, b1, ha1, hb1, hT1, rfl⟩ := hu
    obtain ⟨a2, b2, ha2, hb2, hT2, rfl⟩ := hv
    refine ⟨a1 + a2, b1 + b2, fun i => R.add_mem (ha1 i) (ha2 i), fun l => R.add_mem (hb1 l) (hb2 l),
      fun l hl => by simp [hT1 l hl, hT2 l hl], ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  | smul s u _ hu =>
    obtain ⟨a1, b1, ha1, hb1, hT1, rfl⟩ := hu
    refine ⟨fun i => (s : K) * a1 i, fun l => (s : K) * b1 l, fun i => R.mul_mem s.2 (ha1 i),
      fun l => R.mul_mem s.2 (hb1 l), fun l hl => by simp [hT1 l hl], ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_assoc]

theorem exists_unit_parameter_coeff {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P P' : LogMonomialPresentation π II R) (hM : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R) (hne : II R ≠ monomialHull π II R)
    (j : Fin P.coefficient') (hj : j ∉ hullIndices P) (ξ : K) (hξ : ξ ∈ exponentGeneratorSpan P') (α : Fin P'.coordinates.c → R)
    (hy : P.coordinates.y (P.unit j) = ξ + ∑ t, (α t : K) * P'.coordinates.y t) :
    ∃ t0, t0 ∉ P'.unit '' hullIndices P' ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R (α t0) := by
  classical
  have hess := (isPoint_of_mem_snc_model hX hR).2
  have hprops := snc_log_coord_properties (k := k)
  have memP' := hprops.mem P'.coordinates hess P'.snc
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hsplit : ∀ t, ∃ c' ∈ centerSpan P', ∃ n' ∈ ((Submodule.span (↥R) (_root_.Desingularization.LogRegularModels.nonUnits R) *
      Submodule.span (↥R) (_root_.Desingularization.LogRegularModels.nonUnits R) : Submodule (↥R) K) : Set K),
      (α t : K) * P'.coordinates.y t = c' + n' := by
    intro t
    by_cases ht : t ∈ P'.unit '' hullIndices P'
    · obtain ⟨j', hj', rfl⟩ := ht
      refine ⟨(α (P'.unit j') : K) * P'.coordinates.y (P'.unit j'),
        mul_mem_spanIn (α (P'.unit j')).2 (mem_spanIn_of_mem (Or.inr ⟨j', hj', rfl⟩)), 0, Submodule.zero_mem _, by rw [add_zero]⟩
    · have hα : (α t : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := mem_nonUnits_of' (α t).2 (hcon t ht)
      refine ⟨0, zero_mem_spanIn', (α t : K) * P'.coordinates.y t,
        Submodule.mul_mem_mul (Submodule.subset_span hα) (Submodule.subset_span (memP'.2.1 t)), by rw [zero_add]⟩
  choose cf hcf nf hnf heq using hsplit
  have hξ' : ξ ∈ centerSpan P' := by
    have hsub : exponentGeneratorSpan P' ⊆ centerSpan P' := by
      unfold exponentGeneratorSpan centerSpan
      exact spanIn_subset_spanIn (fun x hx => mem_spanIn_of_mem (Or.inl hx))
    exact hsub hξ
  have hc : ξ + ∑ t, cf t ∈ centerSpan P := by
    apply centerSpan_subset hX hR P' P hM hne
    exact add_mem_spanIn' hξ' (sum_mem_spanIn' _ _ (fun t _ => hcf t))
  have hn : ∑ t, nf t ∈ (Submodule.span (↥R) (_root_.Desingularization.LogRegularModels.nonUnits R) *
      Submodule.span (↥R) (_root_.Desingularization.LogRegularModels.nonUnits R) : Submodule (↥R) K) :=
    Submodule.sum_mem _ (fun t _ => hnf t)
  have hyc : P.coordinates.y (P.unit j) = (ξ + ∑ t, cf t) + ∑ t, nf t := by
    rw [hy, Finset.sum_congr rfl (fun t _ => heq t), Finset.sum_add_distrib]
    ring
  have hc' : ξ + ∑ t, cf t ∈ _root_.Desingularization.LogRegularModels.spanIn R
      (Set.range (fun i => ((P.coordinates.e i : Kˣ) : K)) ∪ P.coordinates.y '' (P.unit '' hullIndices P)) := by
    rw [Set.image_image]
    exact hc
  obtain ⟨a, b, ha, hb, hbT, hceq⟩ := exists_coeffs_of_mem_spanIn' _ _ _ hc'
  have hbj : b (P.unit j) = 0 := by
    apply hbT
    rintro ⟨j', hj', hjj⟩
    exact hj (P.unit_injective hjj ▸ hj')
  have hsum : ∑ i, -a i * ((P.coordinates.e i : Kˣ) : K) +
      ∑ l, ((if l = P.unit j then (1 : K) else 0) - b l) * P.coordinates.y l = ∑ t, nf t := by
    have e1 : ∑ t, nf t = P.coordinates.y (P.unit j) - (ξ + ∑ t, cf t) := by
      rw [hyc]
      ring
    rw [e1, hceq]
    simp only [neg_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hind := hprops.indep P.coordinates hess P.snc (fun i => -a i)
    (fun l => (if l = P.unit j then (1 : K) else 0) - b l) (fun i => R.neg_mem (ha i))
    (fun l => R.sub_mem (by split_ifs <;> first | exact R.one_mem | exact R.zero_mem) (hb l)) (by rw [hsum]; exact hn)
  have h1 := hind.2 (P.unit j)
  rw [if_pos rfl, hbj, sub_zero] at h1
  exact h1.2 isUnitIn_one

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨R.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha3 hb3

private theorem ideal_subset_of_sncSpace' {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X) : π R ⊆ R := by
  obtain ⟨⟨s, -, -, hAff, hXeq⟩, -⟩ := hX.is_variety
  have hR' := hR
  rw [hXeq] at hR'
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.mp hR'
  obtain ⟨S, -, hSA, -, hS⟩ := hX.is_ideal A (hAff A hAs) (fun R' hR'' => by rw [hXeq]; exact Set.mem_biUnion hAs hR'')
  have hAR : (A : Set K) ⊆ R := by
    obtain ⟨p, -, hRe⟩ := hRA
    rw [hRe]
    intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  rw [hS R hRA]
  intro x hx
  have hx' : x ∈ Submodule.span (↥R) S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x h => exact hAR (hSA h)
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem r.2 hx

theorem spanIn_residualExponents_subset {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P P' : LogMonomialPresentation π II R) (hM : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R) (hne : II R ≠ monomialHull π II R) :
    _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' residualExponents P) ⊆ _root_.Desingularization.LogRegularModels.spanIn R (monomial P'.coordinates '' residualExponents P') := by
  classical
  have hess := (isPoint_of_mem_snc_model hX hR).2
  have hprops := snc_log_coord_properties (k := k)
  have memP := hprops.mem P.coordinates hess P.snc
  have memP' := hprops.mem P'.coordinates hess P'.snc
  have hπR : π R ⊆ R := ideal_subset_of_sncSpace' hX hR
  have hconv : ∀ b : Fin P.coordinates.r → ℕ, ∃ w : K, ∃ a : Fin P'.coordinates.r → ℕ,
      _root_.Desingularization.LogRegularModels.IsUnitIn R w ∧ monomial P.coordinates b = w * monomial P'.coordinates a := by
    intro b
    have hrad : π R ⊆ _root_.Desingularization.LogRegularModels.radical R {monomial P.coordinates b} := by
      intro x hx
      have hx1 : x ∈ _root_.Desingularization.LogRegularModels.radical R (π R) := by
        show x ∈ R ∧ ∃ n : ℕ, x ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R (π R)
        exact ⟨hπR hx, 1, by rw [pow_one]; exact mem_spanIn_of_mem hx⟩
      rw [memP.2.2.2.2] at hx1
      obtain ⟨hxR, n, hn⟩ := hx1
      have hn' : x ^ n ∈ Submodule.span (↥R) {∏ i, ((P.coordinates.e i : Kˣ) : K)} := hn
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hn'
      have hle : b ≤ fun _ => ∑ i, b i := fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i)
      have hprod : (∏ i, ((P.coordinates.e i : Kˣ) : K)) ^ (∑ i, b i) = monomial P.coordinates (fun _ => ∑ i, b i) := by
        show _ = ∏ i, ((P.coordinates.e i : Kˣ) : K) ^ (∑ i, b i)
        rw [Finset.prod_pow]
      have e2 : x ^ (n * ∑ i, b i) = ((s : K) ^ (∑ i, b i) * monomial P.coordinates ((fun _ => ∑ i, b i) - b)) * monomial P.coordinates b := by
        rw [pow_mul, ← hs, Subalgebra.smul_def, smul_eq_mul, mul_pow, hprod, monomial_eq_mul_sub P.coordinates hle]
        ring
      show x ∈ R ∧ ∃ m : ℕ, x ^ m ∈ _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates b}
      refine ⟨hxR, n * ∑ i, b i, ?_⟩
      rw [e2]
      exact mul_mem_spanIn (R.mul_mem (R.pow_mem s.2 _) (monomial_mem P.coordinates P.snc _)) (mem_spanIn_of_mem (Set.mem_singleton _))
    obtain ⟨a, ha⟩ := hprops.mono P'.coordinates hess P'.snc (monomial P.coordinates b) (monomial_mem P.coordinates P.snc b)
      (monomial_ne_zero P.coordinates b) hrad
    refine ⟨_, a, ha, ?_⟩
    have hne0 : monomial P'.coordinates a ≠ 0 := monomial_ne_zero P'.coordinates a
    change monomial P.coordinates b = monomial P.coordinates b / monomial P'.coordinates a * monomial P'.coordinates a
    rw [div_mul_cancel₀ _ hne0]
  apply spanIn_subset_spanIn
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨w, a, hw, hba⟩ := hconv b
  have key : ∃ v : K, _root_.Desingularization.LogRegularModels.IsUnitIn R v ∧ monomial P.coordinates b * v ∈ residualSpan P' := by
    simp only [residualExponents, Set.mem_union, Set.mem_iUnion] at hb
    rcases hb with hb | ⟨j, hj, hb⟩
    · refine ⟨1, isUnitIn_one, ?_⟩
      rw [mul_one]
      apply subset_residualSpan hX hR P'
      rw [P.presentation_eq]
      exact mem_spanIn_of_mem (Or.inl ⟨b, hb, rfl⟩)
    · have hjR : P.coordinates.y (P.unit j) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := memP.2.1 (P.unit j)
      have hjR' := hjR
      rw [memP'.2.2.2.1] at hjR'
      have hjR'' : P.coordinates.y (P.unit j) ∈ _root_.Desingularization.LogRegularModels.spanIn R
          (Set.range (fun i => ((P'.coordinates.e i : Kˣ) : K)) ∪ P'.coordinates.y '' Set.univ) := by
        rw [Set.image_univ]
        exact hjR'
      obtain ⟨ca, cb, hca, hcb, -, hdec⟩ := exists_coeffs_of_mem_spanIn' _ _ _ hjR''
      set ξ := ∑ i, ca i * ((P'.coordinates.e i : Kˣ) : K) with hξdef
      have hξ : ξ ∈ exponentGeneratorSpan P' := by
        unfold exponentGeneratorSpan
        exact sum_mem_spanIn' _ _ (fun i _ => mul_mem_spanIn (hca i) (mem_spanIn_of_mem ⟨i, rfl⟩))
      let α : Fin P'.coordinates.c → R := fun t => ⟨cb t, hcb t⟩
      have hy : P.coordinates.y (P.unit j) = ξ + ∑ t, (α t : K) * P'.coordinates.y t := hdec
      clear_value ξ
      obtain ⟨t0, ht0, hα⟩ := exists_unit_parameter_coeff hX hR P P' hM hne j hj ξ hξ α hy
      obtain ⟨D, hDR, hDe, hDy⟩ := exists_parameter_derivation P'.coordinates hess P'.snc t0
      have hf : monomial P.coordinates b * P.coordinates.y (P.unit j) ∈ II R := by
        rw [P.presentation_eq]
        exact mem_spanIn_of_mem (Or.inr (Set.mem_iUnion.mpr ⟨j, b, hb, rfl⟩))
      obtain ⟨-, hDf⟩ := derivation_mem_residualSpan hX hR P' t0 ht0 D hDR hDe hDy _ hf
      set g := w⁻¹ * D w with hgdef
      have hgR : g ∈ R := R.mul_mem hw.2.2 (hDR w hw.1)
      clear_value g
      have hDm : D (monomial P.coordinates b) = g * monomial P.coordinates b := by
        rw [hba, Derivation.leibniz, derivation_monomial P'.coordinates D hDe a, smul_zero, zero_add, smul_eq_mul,
          show g * (w * monomial P'.coordinates a) = monomial P'.coordinates a * D w * (w⁻¹ * w) by rw [hgdef]; ring,
          inv_mul_cancel₀ hw.2.1, mul_one]
      set s := ∑ t, P'.coordinates.y t * D (α t : K) with hsdef
      clear_value s
      have hsum' : D (∑ t, (α t : K) * P'.coordinates.y t) = s + (α t0 : K) := by
        rw [map_sum]
        simp only [Derivation.leibniz, smul_eq_mul, hDy, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsdef]
        ring
      have hDy' : D (P.coordinates.y (P.unit j)) = D ξ + s + (α t0 : K) := by
        rw [hy, map_add, hsum']
        ring
      set v := (α t0 : K) + (D ξ + P.coordinates.y (P.unit j) * g) with hvdef
      clear_value v
      have hDf_eq : D (monomial P.coordinates b * P.coordinates.y (P.unit j)) =
          monomial P.coordinates b * v + monomial P.coordinates b * s := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDy', hDm, hvdef]
        ring
      have hs : s ∈ residualSpan P' := by
        rw [hsdef]
        exact sum_mem_spanIn' _ _ (fun t _ => by
          rw [mul_comm]
          exact mul_mem_spanIn (hDR _ (α t).2) (mem_spanIn_of_mem (Or.inr ⟨t, rfl⟩)))
      have hmv : monomial P.coordinates b * v ∈ residualSpan P' := by
        have e4 : monomial P.coordinates b * v =
            D (monomial P.coordinates b * P.coordinates.y (P.unit j)) - monomial P.coordinates b * s := by
          rw [hDf_eq]
          ring
        rw [e4]
        exact sub_mem_spanIn' hDf (mul_mem_spanIn (monomial_mem P.coordinates P.snc b) hs)
      have hn : D ξ + P.coordinates.y (P.unit j) * g ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
        rw [memP'.2.2.2.1]
        refine add_mem_spanIn' ?_ ?_
        · rw [hξdef, map_sum]
          refine sum_mem_spanIn' _ _ (fun i _ => ?_)
          rw [Derivation.leibniz, hDe i, smul_zero, zero_add, smul_eq_mul, mul_comm]
          exact mul_mem_spanIn (hDR _ (hca i)) (mem_spanIn_of_mem (Or.inl ⟨i, rfl⟩))
        · rw [mul_comm]
          exact mul_mem_spanIn hgR hjR'
      have hvU : _root_.Desingularization.LogRegularModels.IsUnitIn R v := by
        by_contra hvU
        have hvN : v ∈ _root_.Desingularization.LogRegularModels.nonUnits R := mem_nonUnits_of' (by rw [hvdef]; exact R.add_mem (α t0).2 hn.1) hvU
        have hαN : (α t0 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
          have e5 : (α t0 : K) = v - (D ξ + P.coordinates.y (P.unit j) * g) := by
            rw [hvdef]
            ring
          rw [e5, memP'.2.2.2.1]
          rw [memP'.2.2.2.1] at hvN hn
          exact sub_mem_spanIn' hvN hn
        exact hαN.2 hα
      exact ⟨v, hvU, hmv⟩
  obtain ⟨v, hv, hbv⟩ := key
  rw [hba]
  refine mul_monomial_mem_spanIn_residual hX hR P' a ?_ hw.1
  have hwv : _root_.Desingularization.LogRegularModels.IsUnitIn R (w * v) := isUnitIn_mul hw hv
  have e3 : monomial P'.coordinates a = (w * v)⁻¹ * (monomial P.coordinates b * v) := by
    rw [hba, show (w * v)⁻¹ * (w * monomial P'.coordinates a * v) = monomial P'.coordinates a * ((w * v)⁻¹ * (w * v)) by ring,
      inv_mul_cancel₀ hwv.2.1, mul_one]
  rw [e3]
  exact mul_mem_spanIn hwv.2.2 hbv

end
end Desingularization.WeakFactorization.Principalization.IntrinsicExponents
