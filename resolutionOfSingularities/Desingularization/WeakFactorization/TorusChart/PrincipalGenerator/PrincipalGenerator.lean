import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.TorusChart.PrincipalGenerator
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma mem_span_iff_mem_submodule_span {R : Subalgebra k K} {S : Set K} {x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R S ↔ x ∈ Submodule.span R S := by
  exact Iff.rfl

lemma smul_eq_coe_mul {R : Subalgebra k K} (r : R) (x : K) : r • x = (r : K) * x := by
  rfl

lemma mem_span_singleton {R : Subalgebra k K} {γ x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R {γ} ↔ ∃ r ∈ R, x = r * γ := by
  rw [mem_span_iff_mem_submodule_span, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, smul_eq_coe_mul a γ⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, smul_eq_coe_mul _ γ⟩

lemma zero_mem_nonunits (R : Subalgebra k K) : (0 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  refine ⟨R.zero_mem, ?_⟩
  rintro ⟨-, h, -⟩
  exact h rfl

lemma one_not_mem_nonunits (R : Subalgebra k K) : (1 : K) ∉ _root_.Desingularization.LogRegularModels.nonUnits R := by
  rintro ⟨-, h⟩
  refine h ⟨R.one_mem, one_ne_zero, ?_⟩
  rw [inv_one]
  exact R.one_mem

theorem pg_nonUnits_add_mem {R : Subalgebra k K} {A : Set K} (hN : _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R A)
    {a b : K} (ha : a ∈ _root_.Desingularization.LogRegularModels.nonUnits R) (hb : b ∈ _root_.Desingularization.LogRegularModels.nonUnits R) : a + b ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  rw [hN, mem_span_iff_mem_submodule_span] at ha hb ⊢
  exact Submodule.add_mem _ ha hb

theorem pg_nonUnits_mul_mem {R : Subalgebra k K} {A : Set K} (hN : _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R A)
    {r a : K} (hr : r ∈ R) (ha : a ∈ _root_.Desingularization.LogRegularModels.nonUnits R) : r * a ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  rw [hN, mem_span_iff_mem_submodule_span] at ha ⊢
  have h := Submodule.smul_mem _ (⟨r, hr⟩ : R) ha
  rw [smul_eq_coe_mul] at h
  exact h

lemma exists_unit_mul_of_span_singleton {R : Subalgebra k K} {A : Set K} (hN : _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R A)
    {E : Set K} {γ : K} (hγ : γ ∈ _root_.Desingularization.LogRegularModels.spanIn R E) (hE : E ⊆ _root_.Desingularization.LogRegularModels.spanIn R {γ}) (h0 : γ ≠ 0) :
    ∃ e ∈ E, ∃ y, _root_.Desingularization.LogRegularModels.IsUnitIn R y ∧ e = y * γ := by
  by_contra hno
  let S : Submodule R K :=
    { carrier := {x | ∃ r ∈ _root_.Desingularization.LogRegularModels.nonUnits R, x = r * γ}
      add_mem' := by
        rintro a b ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
        exact ⟨r + s, pg_nonUnits_add_mem hN hr hs, by ring⟩
      zero_mem' := ⟨0, zero_mem_nonunits R, by ring⟩
      smul_mem' := by
        rintro c a ⟨r, hr, rfl⟩
        refine ⟨(c : K) * r, pg_nonUnits_mul_mem hN c.2 hr, ?_⟩
        rw [smul_eq_coe_mul]
        ring }
  have hle : Submodule.span R E ≤ S := by
    rw [Submodule.span_le]
    intro e he
    obtain ⟨r, hr, hre⟩ := mem_span_singleton.mp (hE he)
    exact ⟨r, ⟨hr, fun hu => hno ⟨e, he, r, hu, hre⟩⟩, hre⟩
  obtain ⟨r, hr, hrγ⟩ : γ ∈ S := hle ((mem_span_iff_mem_submodule_span).mp hγ)
  have h1 : r * γ = 1 * γ := by rw [one_mul]; exact hrγ.symm
  have hr1 : r = 1 := mul_right_cancel₀ h0 h1
  subst hr1
  exact one_not_mem_nonunits R hr

lemma exists_unit_mul_generator {R : Subalgebra k K} {A : Set K} (hN : _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R A) {E : Set K} {γ : K}
    (hP : _root_.Desingularization.LogRegularModels.spanIn R E = _root_.Desingularization.LogRegularModels.spanIn R {γ}) (hne : ∃ e ∈ E, e ≠ 0) :
    ∃ e0 ∈ E, e0 ≠ 0 ∧ ∃ y, _root_.Desingularization.LogRegularModels.IsUnitIn R y ∧ e0 = y * γ := by
  have hsub : E ⊆ _root_.Desingularization.LogRegularModels.spanIn R {γ} := by
    intro e he
    rw [← hP]
    exact (mem_span_iff_mem_submodule_span).mpr (Submodule.subset_span he)
  have hγ : γ ∈ _root_.Desingularization.LogRegularModels.spanIn R E := by
    rw [hP]
    exact (mem_span_iff_mem_submodule_span).mpr (Submodule.subset_span (Set.mem_singleton γ))
  have h0 : γ ≠ 0 := by
    intro hγ0
    obtain ⟨e, he, hne'⟩ := hne
    obtain ⟨r, -, hr⟩ := mem_span_singleton.mp (hsub he)
    exact hne' (by rw [hr, hγ0, mul_zero])
  obtain ⟨e, he, y, hy, hey⟩ := exists_unit_mul_of_span_singleton hN hγ hsub h0
  have hy' : y ∈ R ∧ y ≠ 0 ∧ y⁻¹ ∈ R := hy
  exact ⟨e, he, by rw [hey]; exact mul_ne_zero hy'.2.1 h0, y, hy, hey⟩

lemma exists_mul_of_mem_span {R : Subalgebra k K} {E : Set K} {γ e0 y : K} (hP : _root_.Desingularization.LogRegularModels.spanIn R E = _root_.Desingularization.LogRegularModels.spanIn R {γ})
    (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) (he0 : e0 = y * γ) : ∀ x ∈ _root_.Desingularization.LogRegularModels.spanIn R E, ∃ s ∈ R, x = s * e0 := by
  intro x hx
  rw [hP] at hx
  obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp hx
  have hy' : y ∈ R ∧ y ≠ 0 ∧ y⁻¹ ∈ R := hy
  refine ⟨r * y⁻¹, R.mul_mem hr hy'.2.2, ?_⟩
  rw [he0, mul_assoc, inv_mul_cancel_left₀ hy'.2.1]

lemma mem_span_of_mem {R : Subalgebra k K} {E : Set K} {x : K} (hx : x ∈ E) : x ∈ _root_.Desingularization.LogRegularModels.spanIn R E := by
  exact (mem_span_iff_mem_submodule_span).mpr (Submodule.subset_span hx)

lemma mem_radical_singleton_iff {R : Subalgebra k K} {μ : K} (hμ : μ ∈ R) (x : K) :
    x ∈ _root_.Desingularization.LogRegularModels.radical R {μ} ↔ ∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∈ (Ideal.span {(⟨μ, hμ⟩ : R)}).radical := by
  constructor
  · rintro ⟨hx, n, hn⟩
    refine ⟨hx, n, ?_⟩
    obtain ⟨r, hr, hrn⟩ := mem_span_singleton.mp hn
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨r, hr⟩, ?_⟩
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    exact hrn.symm
  · rintro ⟨hx, n, hn⟩
    refine ⟨hx, n, ?_⟩
    rw [Ideal.mem_span_singleton'] at hn
    obtain ⟨a, ha⟩ := hn
    have ha' := congrArg Subtype.val ha
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at ha'
    exact mem_span_singleton.mpr ⟨a, a.2, ha'.symm⟩

lemma add_mem_radical {R : Subalgebra k K} {μ x y : K} (hμ : μ ∈ R) (hx : x ∈ _root_.Desingularization.LogRegularModels.radical R {μ}) (hy : y ∈ _root_.Desingularization.LogRegularModels.radical R {μ}) :
    x + y ∈ _root_.Desingularization.LogRegularModels.radical R {μ} := by
  obtain ⟨hx', hxr⟩ := (mem_radical_singleton_iff hμ x).mp hx
  obtain ⟨hy', hyr⟩ := (mem_radical_singleton_iff hμ y).mp hy
  exact (mem_radical_singleton_iff hμ (x + y)).mpr ⟨R.add_mem hx' hy', Ideal.add_mem _ hxr hyr⟩

lemma mul_mem_radical {R : Subalgebra k K} {μ x r : K} (hr : r ∈ R) (hx : x ∈ _root_.Desingularization.LogRegularModels.radical R {μ}) : r * x ∈ _root_.Desingularization.LogRegularModels.radical R {μ} := by
  obtain ⟨hx', n, hn⟩ := hx
  refine ⟨R.mul_mem hr hx', n, ?_⟩
  rw [mul_pow]
  rw [mem_span_iff_mem_submodule_span] at hn ⊢
  have h := Submodule.smul_mem _ ((⟨r, hr⟩ : R) ^ n) hn
  rw [smul_eq_coe_mul, SubmonoidClass.coe_pow] at h
  exact h

lemma zero_mem_radical {R : Subalgebra k K} {μ : K} : (0 : K) ∈ _root_.Desingularization.LogRegularModels.radical R {μ} := by
  refine ⟨R.zero_mem, 1, ?_⟩
  rw [pow_one, mem_span_iff_mem_submodule_span]
  exact Submodule.zero_mem _

lemma mem_radical_of_mem_span {R : Subalgebra k K} {μ : K} (hμ : μ ∈ R) {J : Set K} (hJ : J ⊆ _root_.Desingularization.LogRegularModels.radical R {μ}) :
    ∀ x ∈ _root_.Desingularization.LogRegularModels.spanIn R J, x ∈ _root_.Desingularization.LogRegularModels.radical R {μ} := by
  intro x hx
  rw [mem_span_iff_mem_submodule_span] at hx
  let S : Submodule R K :=
    { carrier := _root_.Desingularization.LogRegularModels.radical R {μ}
      add_mem' := fun ha hb => add_mem_radical hμ ha hb
      zero_mem' := zero_mem_radical
      smul_mem' := by
        intro c a ha
        rw [smul_eq_coe_mul]
        exact mul_mem_radical c.2 ha }
  exact (Submodule.span_le (p := S)).mpr hJ hx

section
variable (X : ToricChart k K)

lemma monomial_add (a b : Fin X.dim → ℤ) : X.monomial (a + b) = X.monomial a * X.monomial b := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

lemma monomial_zero : X.monomial 0 = 1 := by
  simp only [ToricChart.monomial, ofAdd_zero, map_one, Units.val_one]

lemma monomial_ne_zero (a : Fin X.dim → ℤ) : X.monomial a ≠ 0 := by
  simp only [ToricChart.monomial]
  exact Units.ne_zero _

lemma monomial_neg (a : Fin X.dim → ℤ) : X.monomial (-a) = (X.monomial a)⁻¹ := by
  simp only [ToricChart.monomial, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]

lemma monomial_sub (a b : Fin X.dim → ℤ) : X.monomial (a - b) = X.monomial a / X.monomial b := by
  rw [sub_eq_add_neg, monomial_add, monomial_neg, div_eq_mul_inv]

lemma monomial_nsmul (n : ℕ) (a : Fin X.dim → ℤ) : X.monomial (n • a) = X.monomial a ^ n := by
  induction n with
  | zero => rw [zero_nsmul, pow_zero, monomial_zero]
  | succ n ih => rw [succ_nsmul, monomial_add, ih, pow_succ]

lemma monomial_natCast_zsmul (n : ℕ) (a : Fin X.dim → ℤ) : X.monomial ((n : ℤ) • a) = X.monomial a ^ n := by
  have h : ((n : ℤ) • a) = n • a := by
    ext i
    simp
  rw [h]
  exact monomial_nsmul X n a

lemma monomial_sum {ι : Type*} (s : Finset ι) (f : ι → Fin X.dim → ℤ) : X.monomial (∑ i ∈ s, f i) = ∏ i ∈ s, X.monomial (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.prod_empty, monomial_zero]
  · intro i t hi ih
    rw [Finset.sum_insert hi, Finset.prod_insert hi, monomial_add, ih]

end

end Desingularization.WeakFactorization.TorusChart.PrincipalGenerator
