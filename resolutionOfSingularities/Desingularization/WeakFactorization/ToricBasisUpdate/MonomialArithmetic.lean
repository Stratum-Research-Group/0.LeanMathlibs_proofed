import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.SemistableReduction.LogChartAlgebra.BoundaryComponentValuation
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricBasisUpdate
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable (X : ToricChart k K)

theorem monomial_add (a b : Fin X.dim → ℤ) : X.monomial (a + b) = X.monomial a * X.monomial b := by
  unfold ToricChart.monomial
  rw [ofAdd_add, map_mul, Units.val_mul]

theorem monomial_ne_zero (a : Fin X.dim → ℤ) : X.monomial a ≠ 0 := by
  unfold ToricChart.monomial
  exact Units.ne_zero _

theorem monomial_zero : X.monomial 0 = 1 := by
  unfold ToricChart.monomial
  rw [ofAdd_zero, map_one, Units.val_one]

theorem monomial_zsmul (z : ℤ) (a : Fin X.dim → ℤ) : X.monomial (z • a) = X.monomial a ^ z := by
  unfold ToricChart.monomial
  rw [ofAdd_zsmul, map_zpow, Units.val_zpow_eq_zpow_val]

theorem monomial_neg (a : Fin X.dim → ℤ) : X.monomial (-a) = (X.monomial a)⁻¹ := by
  unfold ToricChart.monomial
  rw [ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]

theorem monomial_sub (a b : Fin X.dim → ℤ) : X.monomial (a - b) = X.monomial a / X.monomial b := by
  rw [sub_eq_add_neg, monomial_add, monomial_neg, div_eq_mul_inv]

theorem monomial_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℤ) (v : ι → Fin X.dim → ℤ) :
    X.monomial (∑ i ∈ s, c i • v i) = ∏ i ∈ s, X.monomial (v i) ^ c i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, monomial_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, monomial_add, monomial_zsmul, ih]

end

theorem isUnitIn_mono {R S : Subalgebra k K} (h : R ≤ S) {x : K} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) : _root_.Desingularization.LogRegularModels.IsUnitIn S x := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hx ⊢
  exact ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_of_dominates {S R' : Subalgebra k K} (hd : _root_.Desingularization.LogRegularModels.Dominates R' S) {x : K} (hx : x ∈ S) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R' x) : _root_.Desingularization.LogRegularModels.IsUnitIn S x := by
  by_contra hne
  have hn : x ∈ _root_.Desingularization.LogRegularModels.nonUnits S := by
    unfold _root_.Desingularization.LogRegularModels.nonUnits
    exact ⟨hx, hne⟩
  unfold _root_.Desingularization.LogRegularModels.Dominates at hd
  have h2 := hd.2 hn
  unfold _root_.Desingularization.LogRegularModels.nonUnits at h2
  exact h2.2 hu

theorem mem_nonUnits_of_le {S R' : Subalgebra k K} (h : S ≤ R') {x : K} (hx : x ∈ S) (hn : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R') : x ∈ _root_.Desingularization.LogRegularModels.nonUnits S := by
  unfold _root_.Desingularization.LogRegularModels.nonUnits at hn ⊢
  exact ⟨hx, fun hu => hn.2 (isUnitIn_mono h hu)⟩

theorem zpow_mem_of_isUnitIn {S : Subalgebra k K} {x : K} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn S x) (z : ℤ) : x ^ z ∈ S := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu
  rcases z with n | n
  · simpa using pow_mem hu.1 n
  · rw [zpow_negSucc, ← inv_pow]
    exact pow_mem hu.2.2 _

theorem zpow_mem_of_nonneg {S : Subalgebra k K} {x : K} (hx : x ∈ S) {z : ℤ} (hz : 0 ≤ z) : x ^ z ∈ S := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  simpa using pow_mem hx n

private lemma mem_radical_iff_ideal {S : Subalgebra k K} {T : Set K} {x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.radical S T ↔
      ∃ h : x ∈ S, (⟨x, h⟩ : S) ∈
        Ideal.radical (Submodule.comap (Algebra.linearMap S K) (Submodule.span S T)) := by
  unfold _root_.Desingularization.LogRegularModels.radical _root_.Desingularization.LogRegularModels.spanIn
  constructor
  · rintro ⟨hx, n, hn⟩
    refine ⟨hx, n, ?_⟩
    rw [Submodule.mem_comap]
    simpa using hn
  · rintro ⟨hx, n, hn⟩
    rw [Submodule.mem_comap] at hn
    exact ⟨hx, n, by simpa using hn⟩

theorem radical_subset_radical_of_subset {S : Subalgebra k K} {S0 T : Set K} (h : S0 ⊆ _root_.Desingularization.LogRegularModels.radical S T) : _root_.Desingularization.LogRegularModels.radical S S0 ⊆ _root_.Desingularization.LogRegularModels.radical S T := by
  intro f hf
  rw [mem_radical_iff_ideal] at hf ⊢
  obtain ⟨hfS, hfr⟩ := hf
  refine ⟨hfS, ?_⟩
  have key : Submodule.comap (Algebra.linearMap S K) (Submodule.span S S0) ≤
      Ideal.radical (Submodule.comap (Algebra.linearMap S K) (Submodule.span S T)) := by
    intro r hr
    rw [Submodule.mem_comap] at hr
    have hall : ∀ v ∈ Submodule.span S S0, ∃ hv : v ∈ S, (⟨v, hv⟩ : S) ∈
        Ideal.radical (Submodule.comap (Algebra.linearMap S K) (Submodule.span S T)) := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem y hy => exact mem_radical_iff_ideal.1 (h hy)
      | zero => exact ⟨zero_mem _, zero_mem _⟩
      | add x y _ _ hx hy =>
        obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨hy1, hy2⟩ := hy
        exact ⟨add_mem hx1 hy1, add_mem hx2 hy2⟩
      | smul c x _ hx =>
        obtain ⟨hx1, hx2⟩ := hx
        exact ⟨mul_mem c.2 hx1, Ideal.mul_mem_left _ c hx2⟩
    obtain ⟨_, h2⟩ := hall _ hr
    simpa using h2
  have h3 := Ideal.radical_mono key hfr
  rwa [Ideal.radical_idem] at h3

theorem radical_singleton_eq_of_mem {S : Subalgebra k K} {x y : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.radical S {y}) (hy : y ∈ _root_.Desingularization.LogRegularModels.radical S {x}) :
    _root_.Desingularization.LogRegularModels.radical S {x} = _root_.Desingularization.LogRegularModels.radical S {y} := by
  apply Set.Subset.antisymm
  · exact radical_subset_radical_of_subset (Set.singleton_subset_iff.2 hx)
  · exact radical_subset_radical_of_subset (Set.singleton_subset_iff.2 hy)

theorem mem_radical_singleton_of_pow_eq {S : Subalgebra k K} {x y : K} (hx : x ∈ S) (n : ℕ) {r : K} (hr : r ∈ S)
    (h : x ^ n = r * y) : x ∈ _root_.Desingularization.LogRegularModels.radical S {y} := by
  unfold _root_.Desingularization.LogRegularModels.radical _root_.Desingularization.LogRegularModels.spanIn
  refine ⟨hx, n, ?_⟩
  rw [SetLike.mem_coe, h]
  exact Submodule.smul_mem _ (⟨r, hr⟩ : S) (Submodule.subset_span rfl)

private lemma exists_factor_pow {S : Subalgebra k K} {b : K} (hb : b ∈ S) {e e' n : ℕ}
    (hn : e ≤ n) (h : (e = 0 ↔ e' = 0) ∨ _root_.Desingularization.LogRegularModels.IsUnitIn S b) :
    ∃ r ∈ S, b ^ (e' * n) = r * b ^ e := by
  rcases h with h | h
  · by_cases he : e = 0
    · exact ⟨b ^ (e' * n), pow_mem hb _, by simp [he]⟩
    · have he' : e' ≠ 0 := fun h0 => he (h.2 h0)
      have hle : e ≤ e' * n := le_trans hn (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero he'))
      refine ⟨b ^ (e' * n - e), pow_mem hb _, ?_⟩
      rw [← pow_add, Nat.sub_add_cancel hle]
  · unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h
    obtain ⟨_, hb0, hbi⟩ := h
    refine ⟨b ^ (e' * n) * b⁻¹ ^ e, mul_mem (pow_mem hb _) (pow_mem hbi _), ?_⟩
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0, one_pow, mul_one]

theorem prod_pow_mem_radical_of_support {ι : Type*} [Fintype ι] (S : Subalgebra k K) (a : ι → K) (ha : ∀ t, a t ∈ S)
    (e e' : ι → ℕ) (h : ∀ t, (e t = 0 ↔ e' t = 0) ∨ _root_.Desingularization.LogRegularModels.IsUnitIn S (a t)) :
    ∏ t, a t ^ e' t ∈ _root_.Desingularization.LogRegularModels.radical S {∏ t, a t ^ e t} := by
  classical
  have hn : ∀ t, e t ≤ ∑ s, e s := fun t =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  choose r hr hre using fun t => exists_factor_pow (ha t) (hn t) (h t)
  apply mem_radical_singleton_of_pow_eq (prod_mem fun t _ => pow_mem (ha t) _) (∑ s, e s)
    (prod_mem fun t _ => hr t)
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← pow_mul, hre t]

theorem radical_prod_pow_eq_of_support {ι : Type*} [Fintype ι] (S : Subalgebra k K) (a : ι → K) (ha : ∀ t, a t ∈ S)
    (e e' : ι → ℕ) (h : ∀ t, (e t = 0 ↔ e' t = 0) ∨ _root_.Desingularization.LogRegularModels.IsUnitIn S (a t)) :
    _root_.Desingularization.LogRegularModels.radical S {∏ t, a t ^ e t} = _root_.Desingularization.LogRegularModels.radical S {∏ t, a t ^ e' t} := by
  exact radical_singleton_eq_of_mem
    (prod_pow_mem_radical_of_support S a ha e' e (fun t => (h t).imp Iff.symm id))
    (prod_pow_mem_radical_of_support S a ha e e' h)

end Desingularization.WeakFactorization.ToricBasisUpdate
