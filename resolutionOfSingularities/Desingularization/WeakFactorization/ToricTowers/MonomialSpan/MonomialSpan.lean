import Desingularization.WeakFactorization.ToricTowers.SpanUnit.SpanUnit
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.TorusChart.CenterTransversality SpanUnit

universe u

namespace MonomialSpan
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_span_singleton {R : Subalgebra k K} {f y : K} : f ∈ _root_.Desingularization.LogRegularModels.spanIn R {y} ↔ ∃ a ∈ R, f = a * y := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem span_subset_of_subset_span {R : Subalgebra k K} {A B : Set K} (h : A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B) : _root_.Desingularization.LogRegularModels.spanIn R A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at h ⊢
  exact fun x hx => (Submodule.span_le.mpr h) hx

theorem span_mono {R : Subalgebra k K} {A B : Set K} (h : A ⊆ B) : _root_.Desingularization.LogRegularModels.spanIn R A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact fun x hx => Submodule.span_mono h hx

theorem subset_span {R : Subalgebra k K} {A : Set K} : A ⊆ _root_.Desingularization.LogRegularModels.spanIn R A := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact Submodule.subset_span

theorem span_span_of_le {R0 R : Subalgebra k K} (h : R0 ≤ R) (T : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R0 T) = _root_.Desingularization.LogRegularModels.spanIn R T := by
  apply Set.Subset.antisymm
  · apply span_subset_of_subset_span
    intro x hx
    unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
    rw [SetLike.mem_coe] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul a y _ hy =>
      have key : a • y = (⟨(a : K), h a.2⟩ : R) • y := by
        rw [Subalgebra.smul_def, Subalgebra.smul_def]
      rw [key]
      exact Submodule.smul_mem _ _ hy
  · exact span_mono subset_span

theorem span_span (R : Subalgebra k K) (T : Set K) : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R T) = _root_.Desingularization.LogRegularModels.spanIn R T := by
  exact span_span_of_le le_rfl T

theorem span_empty (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.spanIn R (∅ : Set K) = _root_.Desingularization.LogRegularModels.spanIn R {0} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_empty, Submodule.span_zero_singleton]

theorem eq_zero_of_mem_span_empty {R : Subalgebra k K} {f : K} (h : f ∈ _root_.Desingularization.LogRegularModels.spanIn R (∅ : Set K)) : f = 0 := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at h
  rw [Submodule.span_empty, Submodule.bot_coe, Set.mem_singleton_iff] at h
  exact h

theorem graded_ideal_congr {aa aa' : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {N : ℕ} {sg : ℤ} {S : Finset ℤ} {w : ℤ} {R : Subalgebra k K}
    (h : ∀ l, aa l R = aa' l R) : gradedIdealSum aa N sg S w R = gradedIdealSum aa' N sg S w R := by
  simp only [gradedIdealSum, weightedSections, h]

theorem span_pow_mul_principal (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {N : ℕ} (hN : 0 < N)
    {M Gs : Set K} (hM0 : (0 : K) ∉ M) {g0 b : K} (hG : Gs = _root_.Desingularization.LogRegularModels.spanIn R {g0}) (hGm : Gs = _root_.Desingularization.LogRegularModels.spanIn R (Gs ∩ M))
    (hb : ∀ t ∈ Gs ∩ M, t ^ N * b ∈ M) :
    (∃ h, _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ g ∈ Gs, f = g ^ N * b} = _root_.Desingularization.LogRegularModels.spanIn R {h}) ∧
    _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ g ∈ Gs, f = g ^ N * b} = _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R {f | ∃ g ∈ Gs, f = g ^ N * b} ∩ M) := by
  haveI : IsLocalRing R := hB.2.mp hRl
  
  have hmulG : ∀ g ∈ Gs, ∃ a ∈ R, g = a * g0 := fun g hg => by
    rw [hG] at hg
    exact mem_span_singleton.mp hg
  have hg0 : g0 ∈ Gs := by
    rw [hG]
    exact subset_span (Set.mem_singleton g0)
  have hP : {f | ∃ g ∈ Gs, f = g ^ N * b} ⊆
      _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ g ∈ Gs, f = g ^ N * b} := subset_span
  refine ⟨⟨g0 ^ N * b, Set.Subset.antisymm ?_ ?_⟩, Set.Subset.antisymm ?_ ?_⟩
  · apply span_subset_of_subset_span
    rintro f ⟨g, hg, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hmulG g hg
    exact mem_span_singleton.mpr ⟨a ^ N, pow_mem ha N, by ring⟩
  · apply span_subset_of_subset_span
    rintro f rfl
    exact hP ⟨g0, hg0, rfl⟩
  · apply span_subset_of_subset_span
    rintro f ⟨g, hg, rfl⟩
    by_cases hne : (Gs ∩ M).Nonempty
    · obtain ⟨t0, ht0G, ht0M⟩ := hne
      have hg0ne : g0 ≠ 0 := by
        rintro h0
        obtain ⟨a, _, rfl⟩ := hmulG t0 ht0G
        rw [h0, mul_zero] at ht0M
        exact hM0 ht0M
      
      have hone : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R
          {c | c ∈ R ∧ c * g0 ∈ Gs ∩ M} := by
        have hsp : g0 ∈ _root_.Desingularization.LogRegularModels.spanIn R (Gs ∩ M) := hGm ▸ hg0
        have key : ∀ y ∈ _root_.Desingularization.LogRegularModels.spanIn R (Gs ∩ M),
            g0⁻¹ * y ∈ _root_.Desingularization.LogRegularModels.spanIn R {c | c ∈ R ∧ c * g0 ∈ Gs ∩ M} := by
          intro y hy
          unfold _root_.Desingularization.LogRegularModels.spanIn at hy ⊢
          rw [SetLike.mem_coe] at hy ⊢
          induction hy using Submodule.span_induction with
          | mem z hz =>
            obtain ⟨a, ha, rfl⟩ := hmulG z hz.1
            apply Submodule.subset_span
            have e : g0⁻¹ * (a * g0) = a := by field_simp
            rw [e]
            exact ⟨ha, hz⟩
          | zero => rw [mul_zero]; exact Submodule.zero_mem _
          | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
          | smul a y _ hy =>
            have : g0⁻¹ * (a • y) = a • (g0⁻¹ * y) := by
              rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, mul_left_comm]
            rw [this]
            exact Submodule.smul_mem _ _ hy
        have := key g0 hsp
        rwa [inv_mul_cancel₀ hg0ne] at this
      obtain ⟨c, ⟨hcR, hcGM⟩, hcu⟩ := SpanUnit.exists_unit_of_one_mem_span this (by intro c hc; exact hc.1) hone
      obtain ⟨_, hc0, hcinv⟩ := hcu
      obtain ⟨a, ha, rfl⟩ := hmulG g hg
      have hmem : (c * g0) ^ N * b ∈ _root_.Desingularization.LogRegularModels.spanIn R
          {f | ∃ g ∈ Gs, f = g ^ N * b} ∩ M := ⟨hP ⟨c * g0, hcGM.1, rfl⟩, hb _ hcGM⟩
      have heq : (a * g0) ^ N * b = (a * c⁻¹) ^ N * ((c * g0) ^ N * b) := by
        rw [← mul_assoc, ← mul_pow, show a * c⁻¹ * (c * g0) = a * g0 by field_simp]
      rw [heq]
      unfold _root_.Desingularization.LogRegularModels.spanIn
      rw [SetLike.mem_coe]
      have hs := Submodule.smul_mem (Submodule.span R (_root_.Desingularization.LogRegularModels.spanIn R
          {f | ∃ g ∈ Gs, f = g ^ N * b} ∩ M)) (⟨(a * c⁻¹) ^ N, pow_mem (mul_mem ha hcinv) N⟩ : R)
          (Submodule.subset_span hmem)
      rwa [Subalgebra.smul_def, smul_eq_mul] at hs
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne] at hGm
      have hg' : g = 0 := eq_zero_of_mem_span_empty (hGm ▸ hg)
      rw [hg', zero_pow (Nat.pos_iff_ne_zero.mp hN), zero_mul]
      unfold _root_.Desingularization.LogRegularModels.spanIn
      exact Submodule.zero_mem _
  · exact span_subset_of_subset_span (fun f hf => hf.1)

theorem monomial_ne_zero (X : ToricChart k K) (m : Fin X.dim → ℤ) : X.monomial m ≠ 0 := by
  unfold ToricChart.monomial
  exact Units.ne_zero _

theorem pow_mul_monomial_mem_monomials (X : ToricChart k K) {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (W : ToricChartData X N sg R D)
    (hCO : GoodChart X) (hN : 0 < N) (c : ℤ → Fin X.dim → ℤ) (w : ℤ) (hcw : X.weight (c w) = w) (hmk : W.Marked (c w))
    (hord : ∀ i, 0 ≤ W.coordinateExponent i (c w)) {t : K} (ht : t ∈ _root_.Desingularization.LogRegularModels.monomials D R) :
    t ^ N * X.monomial ((N : ℤ) • c w - w • W.weightMap) ∈ _root_.Desingularization.LogRegularModels.monomials D R := by
  have hwm : X.weight W.weightMap = (N : ℤ) := W.3
  have hm0 : X.weight ((N : ℤ) • c w - w • W.weightMap) = 0 := by
    simp only [ToricChart.weight] at hcw hwm ⊢
    rw [map_sub, map_zsmul, map_zsmul, hcw, hwm, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  obtain ⟨huR, hu0, huinv⟩ := (hCO.2.2 N sg R D W).2.2.1 _ hm0
  have hcoordR : ∀ i, W.coordinate i ∈ R := fun i => (W.6 i).1
  have hP2 : ∏ j, W.unit j ^ (W.unitShifted j) ((N : ℤ) • c w - w • W.weightMap) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    rw [W.9 j _ hm0]
    have hcj : c w j = 0 := hmk j j.2
    have hwj : W.weightMap j = 0 := W.10 j j.2
    simp [hcj, hwj]
  have he : ∀ i, 0 ≤ W.coordShifted i ((N : ℤ) • c w - w • W.weightMap) := by
    intro i
    have h := hord i
    unfold ToricChartData.coordinateExponent at h
    rw [hcw] at h
    have hNq : (0 : ℚ) < N := by exact_mod_cast hN
    have h2 := mul_nonneg h hNq.le
    rw [div_mul_cancel₀ _ hNq.ne'] at h2
    exact_mod_cast h2
  set e : Fin W.numCoords → ℕ := fun i => (W.coordShifted i ((N : ℤ) • c w - w • W.weightMap)).toNat with he_def
  have hP1 : ∏ i, W.coordinate i ^ (W.coordShifted i) ((N : ℤ) • c w - w • W.weightMap) =
      ∏ i, W.coordinate i ^ e i := by
    apply Finset.prod_congr rfl
    intro i _
    rw [he_def]
    dsimp only
    rw [← zpow_natCast, Int.toNat_of_nonneg (he i)]
  set u := X.monomial ((N : ℤ) • c w - w • W.weightMap) /
      ((∏ i, W.coordinate i ^ (W.coordShifted i) ((N : ℤ) • c w - w • W.weightMap)) *
        ∏ j, W.unit j ^ (W.unitShifted j) ((N : ℤ) • c w - w • W.weightMap)) with hu_def
  have hden : (∏ i, W.coordinate i ^ (W.coordShifted i) ((N : ℤ) • c w - w • W.weightMap)) *
      ∏ j, W.unit j ^ (W.unitShifted j) ((N : ℤ) • c w - w • W.weightMap) ≠ 0 := by
    intro h0
    apply hu0
    rw [hu_def, h0, div_zero]
  have hmono : X.monomial ((N : ℤ) • c w - w • W.weightMap) = u * ∏ i, W.coordinate i ^ e i := by
    rw [hu_def, div_mul_eq_mul_div, ← hP1, hP2, mul_one]
    rw [hP2, mul_one] at hden
    rw [mul_div_assoc, div_self hden, mul_one]
  have hP1R : ∏ i, W.coordinate i ^ e i ∈ R := prod_mem fun i _ => pow_mem (hcoordR i) _
  unfold _root_.Desingularization.LogRegularModels.monomials at ht ⊢
  obtain ⟨htR, ht0, htD⟩ := ht
  refine ⟨?_, mul_ne_zero (pow_ne_zero N ht0) (monomial_ne_zero X _), ?_⟩
  · rw [hmono]
    exact mul_mem (pow_mem htR N) (mul_mem huR hP1R)
  · intro f hf
    obtain ⟨hfR, n, hfn⟩ := htD hf
    obtain ⟨α, hα, hfn⟩ := mem_span_singleton.mp hfn
    have hfD : f ∈ _root_.Desingularization.LogRegularModels.radical R (D R) :=
      ⟨hfR, 1, by rw [pow_one]; exact subset_span hf⟩
    rw [W.8] at hfD
    obtain ⟨-, p, hfp⟩ := hfD
    obtain ⟨β, hβ, hfp⟩ := mem_span_singleton.mp hfp
    set E := ∑ i, e i with hE
    have hQE : (∏ i, W.coordinate i) ^ E = (∏ i, W.coordinate i ^ e i) * ∏ i, W.coordinate i ^ (E - e i) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← pow_add, Nat.add_sub_cancel' (Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i))]
    have hRest : ∏ i, W.coordinate i ^ (E - e i) ∈ R := prod_mem fun i _ => pow_mem (hcoordR i) _
    refine ⟨hfR, n * N + p * E, mem_span_singleton.mpr
      ⟨α ^ N * β ^ E * (∏ i, W.coordinate i ^ (E - e i)) * u⁻¹,
        mul_mem (mul_mem (mul_mem (pow_mem hα N) (pow_mem hβ E)) hRest) huinv, ?_⟩⟩
    rw [pow_add, pow_mul, pow_mul, hfn, hfp, hmono, mul_pow, mul_pow, hQE]
    field_simp

end MonomialSpan

open MonomialSpan

private theorem dominates_trans_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {A B C : Subalgebra k K}
    (h1 : _root_.Desingularization.LogRegularModels.Dominates A B)
    (h2 : _root_.Desingularization.LogRegularModels.Dominates B C) :
    _root_.Desingularization.LogRegularModels.Dominates A C := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at *
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem isLocal_of_mem_normalVariety {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : _root_.Desingularization.LogRegularModels.Model k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, hXs⟩, -⟩ := hX
  rw [hXs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, -, hA⟩ := hR
  exact ((Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k).1.mp hA).1

private theorem eq_of_dominates_of_normalVariety {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : _root_.Desingularization.LogRegularModels.Model k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {R R0 R1 : Subalgebra k K}
    (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (h0 : R0 ∈ X) (h1 : R1 ∈ X)
    (d0 : _root_.Desingularization.LogRegularModels.Dominates R R0)
    (d1 : _root_.Desingularization.LogRegularModels.Dominates R R1) : R0 = R1 := by
  obtain ⟨O, hO, hOR⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isValuationSubalgebra_dominates hRl
  exact hX.2 R0 h0 R1 h1 O hO (dominates_trans_aux hOR d0) (dominates_trans_aux hOR d1)

theorem tower_weight_ideal_principal_monomial_of (k : Type u) [Field k] [PerfectField k] (hA : WeightIdealLocal' k) (hC : GoodChartOfIsChartAt k) :
    TowerWeightIdealPrincipalMonomial k := by
  intro K L _ _ _ _ S T r X D hH hXn hTr Sg hSg hcard w hw R hR hPr hMo
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hRl := isLocal_of_mem_normalVariety hXn hR
  have hTl : _root_.Desingularization.LogRegularModels.IsNormalVariety T.last := (hH.5 (Fin.last T.length)).2
  have hWs : _root_.Desingularization.LogRegularModels.IsNormalVariety S.wallSpace.space := S.wallSpace.isVariety_space
  have hAdm : S.Admissible := hH.1
  have hN : 0 < S.bound := lt_of_le_of_lt (Nat.zero_le w) hw
  have hM0 : (0 : K) ∉ _root_.Desingularization.LogRegularModels.monomials D R := by
    intro h
    unfold _root_.Desingularization.LogRegularModels.monomials at h
    exact h.2.1 rfl
  by_cases hex : ∃ x ∈ S.wallSpace.space, ∃ R0 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R0 ∧
      _root_.Desingularization.LogRegularModels.Dominates R0 x ∧ ∃ a, anchorOf S T r x R0 = some a
  · obtain ⟨x, hx, R0, hR0, hRR0, hR0x, a, ha⟩ := hex
    obtain ⟨R0', hR0', hRR0', hR0'x, a', ha', W, -, hWwm, -, ⟨cf, hcf⟩, -⟩ :=
      hTr x hx R hR (dominates_trans_aux hRR0 hR0x)
    have e0 : R0 = R0' := eq_of_dominates_of_normalVariety hTl hRl hR0 hR0' hRR0 hRR0'
    subst e0
    have ea : a = a' := Option.some.inj (ha.symm.trans ha')
    subst ea
    have hR0l := isLocal_of_mem_normalVariety hTl hR0
    have hGs : coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg (w : ℤ) R =
        pulledGradedIdeal S T Sg (w : ℤ) R := by
      unfold pulledGradedIdeal _root_.Desingularization.LogRegularModels.pullback
      have hset : {f | ∃ R1 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R1 ∧
          f ∈ gradedIdealSum S.weightIdeal S.bound S.sign Sg (w : ℤ) R1} =
          gradedIdealSum S.weightIdeal S.bound S.sign Sg (w : ℤ) R0 := by
        ext f
        constructor
        · rintro ⟨R1, hR1, hRR1, hf⟩
          rwa [eq_of_dominates_of_normalVariety hTl hRl hR1 hR0 hRR1 hRR0] at hf
        · intro hf
          exact ⟨R0, hR0, hRR0, hf⟩
      rw [hset, graded_ideal_congr (aa' := chartWeightIdeal (S.chamberIndex x))
        (fun l => hA K L S hAdm x hx R0 hR0l hR0x l), a.5 Sg (w : ℤ)]
      unfold coefficientIdeal
      exact (span_span_of_le hRR0.1 _).symm
    have hJ : towerWeightIdeal S T r Sg w R = _root_.Desingularization.LogRegularModels.spanIn R
        {f | ∃ g ∈ coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg (w : ℤ) R,
          f = g ^ S.bound * (S.chamberIndex x).monomial
            ((S.bound : ℤ) • a.characterFamily.coefficient (w : ℤ) - (w : ℤ) • a.toric.weightMap)} := by
      unfold towerWeightIdeal
      show _root_.Desingularization.LogRegularModels.spanIn R _ = _
      congr 1
      ext f
      constructor
      · rintro ⟨x', hx', R1, hR1, hRR1, hR1x', a1, ha1, g, hg, rfl⟩
        have e1 : R0 = R1 := eq_of_dominates_of_normalVariety hTl hRl hR0 hR1 hRR0 hRR1
        subst e1
        have ex : x = x' := eq_of_dominates_of_normalVariety hWs hR0l hx hx' hR0x hR1x'
        subst ex
        have ea1 : a = a1 := Option.some.inj (ha.symm.trans ha1)
        subst ea1
        exact ⟨g, hg, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨x, hx, R0, hR0, hRR0, hR0x, a, ha, g, hg, rfl⟩
    obtain ⟨g0, hg0⟩ := hPr
    have hCO : GoodChart (S.chamberIndex x) := by
      have h4 := hAdm
      unfold WallSideData.Admissible at h4
      exact hC K L S.fieldMap S.baseSpace S.centerIdeal S.wallSpace x (S.chamberIndex x) hx (h4.2.2.2.1 x hx).1
    have hb : ∀ t ∈ coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg (w : ℤ) R ∩
        _root_.Desingularization.LogRegularModels.monomials D R,
        t ^ S.bound * (S.chamberIndex x).monomial
          ((S.bound : ℤ) • a.characterFamily.coefficient (w : ℤ) - (w : ℤ) • a.toric.weightMap) ∈
        _root_.Desingularization.LogRegularModels.monomials D R := by
      intro t ht
      have := pow_mul_monomial_mem_monomials (S.chamberIndex x) W hCO hN a.characterFamily.coefficient (w : ℤ)
        (hcf ▸ cf.2 (w : ℤ)) (hcf ▸ cf.3 (w : ℤ)) (hcf ▸ cf.4 (w : ℤ)) ht.2
      rwa [hWwm] at this
    obtain ⟨⟨h, hh⟩, hm⟩ := span_pow_mul_principal hB hRl hN hM0 (hGs.trans hg0) (by rw [hGs]; exact hMo) hb
    unfold IsPrincipalAt _root_.Desingularization.LogRegularModels.IsMonomialIdeal
    rw [hJ]
    exact ⟨⟨h, hh⟩, hm⟩
  · have hJ : towerWeightIdeal S T r Sg w R =
        _root_.Desingularization.LogRegularModels.spanIn R (∅ : Set K) := by
      unfold towerWeightIdeal
      show _root_.Desingularization.LogRegularModels.spanIn R _ = _
      congr 1
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, R0, hR0, h1, h2, a, ha, -⟩
      exact hex ⟨x, hx, R0, hR0, h1, h2, a, ha⟩
    unfold IsPrincipalAt _root_.Desingularization.LogRegularModels.IsMonomialIdeal
    rw [hJ]
    refine ⟨⟨0, span_empty R⟩, ?_⟩
    have hempty : _root_.Desingularization.LogRegularModels.spanIn R (∅ : Set K) ∩
        _root_.Desingularization.LogRegularModels.monomials D R = ∅ := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      rw [eq_zero_of_mem_span_empty h1] at h2
      exact hM0 h2
    rw [hempty]

end Desingularization.WeakFactorization.ToricTowers
