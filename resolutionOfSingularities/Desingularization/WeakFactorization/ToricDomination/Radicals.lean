import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricDomination
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma mem_span_iff_submodule_span {R : Subalgebra k K} {S : Set K} {x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R S ↔ x ∈ Submodule.span R S := by
  exact Iff.rfl

lemma smul_eq_mul_coe {R : Subalgebra k K} (r : R) (x : K) : r • x = (r : K) * x := by
  rw [Subalgebra.smul_def, smul_eq_mul]

lemma mem_span_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ S) : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  exact Submodule.subset_span hx

lemma mem_span_singleton_iff_exists_mul {R : Subalgebra k K} {γ x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R {γ} ↔ ∃ r ∈ R, x = r * γ := by
  change x ∈ Submodule.span R {γ} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, smul_eq_mul_coe a γ⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, smul_eq_mul_coe _ γ⟩

lemma span_mono_subalgebra {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R' S := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' S
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have h' := Submodule.smul_mem (Submodule.span R' S) (⟨(r : K), h r.2⟩ : R') ha
    rw [smul_eq_mul_coe] at h' ⊢
    exact h'

lemma div_mem_of_mem_span {x R : Subalgebra k K} (h : x ≤ R) {S : Set K} {γ : K} (hS : ∀ s ∈ S, s / γ ∈ R) :
    ∀ f ∈ _root_.Desingularization.LogRegularModels.spanIn x S, f / γ ∈ R := by
  intro f hf
  change f ∈ Submodule.span x S at hf
  induction hf using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => rw [zero_div]; exact R.zero_mem
  | add a b _ _ ha hb => rw [add_div]; exact R.add_mem ha hb
  | smul r a _ ha =>
    rw [smul_eq_mul_coe, mul_div_assoc]
    exact R.mul_mem (h r.2) ha

lemma span_subset_of_subset_subalgebra {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro y hy
  change y ∈ Submodule.span R S at hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact h hz
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha =>
    rw [smul_eq_mul_coe]
    exact R.mul_mem r.2 ha

lemma span_span_of_le_subalgebra {x R : Subalgebra k K} (h : x ≤ R) (S : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn x S) = _root_.Desingularization.LogRegularModels.spanIn R S := by
  apply Set.Subset.antisymm
  · intro y hy
    have h1 : Submodule.span R (_root_.Desingularization.LogRegularModels.spanIn x S) ≤ Submodule.span R S :=
      Submodule.span_le.mpr (span_mono_subalgebra h S)
    exact h1 hy
  · intro y hy
    have h1 : Submodule.span R S ≤ Submodule.span R (_root_.Desingularization.LogRegularModels.spanIn x S) :=
      Submodule.span_mono (fun s hs => mem_span_of_mem hs)
    exact h1 hy

lemma mem_radical_singleton_iff {R : Subalgebra k K} {μ : K} (hμ : μ ∈ R) (x : K) :
    x ∈ _root_.Desingularization.LogRegularModels.radical R {μ} ↔ ∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∈ (Ideal.span {(⟨μ, hμ⟩ : R)}).radical := by
  change (x ∈ R ∧ ∃ n : ℕ, x ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R {μ}) ↔ _
  constructor
  · rintro ⟨hx, n, hn⟩
    refine ⟨hx, Ideal.mem_radical_iff.2 ⟨n, ?_⟩⟩
    obtain ⟨r, hr, e⟩ := mem_span_singleton_iff_exists_mul.1 hn
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨r, hr⟩, Subtype.ext ?_⟩
    simpa using e.symm
  · rintro ⟨hx, hrad⟩
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.1 hrad
    refine ⟨hx, n, ?_⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hn
    refine mem_span_singleton_iff_exists_mul.2 ⟨a, a.2, ?_⟩
    have e := congrArg Subtype.val ha
    simpa using e.symm

lemma add_mem_radical {R : Subalgebra k K} {μ x y : K} (hμ : μ ∈ R) (hx : x ∈ _root_.Desingularization.LogRegularModels.radical R {μ}) (hy : y ∈ _root_.Desingularization.LogRegularModels.radical R {μ}) :
    x + y ∈ _root_.Desingularization.LogRegularModels.radical R {μ} := by
  rw [mem_radical_singleton_iff hμ] at hx hy ⊢
  obtain ⟨hx', hx''⟩ := hx
  obtain ⟨hy', hy''⟩ := hy
  exact ⟨R.add_mem hx' hy', Ideal.add_mem _ hx'' hy''⟩

lemma mul_mem_radical {R : Subalgebra k K} {μ x r : K} (hr : r ∈ R) (hx : x ∈ _root_.Desingularization.LogRegularModels.radical R {μ}) : r * x ∈ _root_.Desingularization.LogRegularModels.radical R {μ} := by
  change x ∈ R ∧ ∃ n : ℕ, x ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R {μ} at hx
  obtain ⟨hxR, n, hn⟩ := hx
  show r * x ∈ R ∧ ∃ n : ℕ, (r * x) ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R {μ}
  refine ⟨R.mul_mem hr hxR, n, ?_⟩
  rw [mul_pow]
  have h' := Submodule.smul_mem (Submodule.span R ({μ} : Set K)) (⟨r ^ n, R.pow_mem hr n⟩ : R) hn
  rw [smul_eq_mul_coe] at h'
  exact h'

lemma zero_mem_radical {R : Subalgebra k K} {μ : K} : (0 : K) ∈ _root_.Desingularization.LogRegularModels.radical R {μ} := by
  show (0 : K) ∈ R ∧ ∃ n : ℕ, (0 : K) ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R {μ}
  refine ⟨R.zero_mem, 1, ?_⟩
  rw [pow_one]
  exact (Submodule.span R ({μ} : Set K)).zero_mem

lemma span_subset_radical_singleton {R : Subalgebra k K} {μ : K} (hμ : μ ∈ R) {J : Set K} (hJ : J ⊆ _root_.Desingularization.LogRegularModels.radical R {μ}) :
    ∀ x ∈ _root_.Desingularization.LogRegularModels.spanIn R J, x ∈ _root_.Desingularization.LogRegularModels.radical R {μ} := by
  intro x hx
  change x ∈ Submodule.span R J at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hJ hy
  | zero => exact zero_mem_radical
  | add a b _ _ ha hb => exact add_mem_radical hμ ha hb
  | smul r a _ ha =>
    rw [smul_eq_mul_coe]
    exact mul_mem_radical r.2 ha

lemma mem_radical_of_pow_mem {R : Subalgebra k K} {μ f : K} (n : ℕ) (hf : f ∈ R) (h : f ^ n ∈ _root_.Desingularization.LogRegularModels.radical R {μ}) :
    f ∈ _root_.Desingularization.LogRegularModels.radical R {μ} := by
  change f ^ n ∈ R ∧ ∃ m : ℕ, (f ^ n) ^ m ∈ _root_.Desingularization.LogRegularModels.spanIn R {μ} at h
  obtain ⟨_, m, hm⟩ := h
  show f ∈ R ∧ ∃ m : ℕ, f ^ m ∈ _root_.Desingularization.LogRegularModels.spanIn R {μ}
  refine ⟨hf, n * m, ?_⟩
  rw [pow_mul]
  exact hm

lemma radical_subset_radical_singleton {R : Subalgebra k K} {S : Set K} {μ : K} (hμ : μ ∈ R) (hS : S ⊆ _root_.Desingularization.LogRegularModels.radical R {μ}) :
    _root_.Desingularization.LogRegularModels.radical R S ⊆ _root_.Desingularization.LogRegularModels.radical R {μ} := by
  intro y hy
  change y ∈ R ∧ ∃ n : ℕ, y ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R S at hy
  obtain ⟨hyR, n, hn⟩ := hy
  exact mem_radical_of_pow_mem n hyR (span_subset_radical_singleton hμ hS _ hn)

lemma radical_singleton_subset_of_mem {R : Subalgebra k K} {S : Set K} {μ : K} (hμ : μ ∈ _root_.Desingularization.LogRegularModels.radical R S) : _root_.Desingularization.LogRegularModels.radical R {μ} ⊆ _root_.Desingularization.LogRegularModels.radical R S := by
  intro y hy
  change μ ∈ R ∧ ∃ m : ℕ, μ ^ m ∈ _root_.Desingularization.LogRegularModels.spanIn R S at hμ
  change y ∈ R ∧ ∃ n : ℕ, y ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R {μ} at hy
  obtain ⟨_, m, hm⟩ := hμ
  obtain ⟨hyR, n, hn⟩ := hy
  obtain ⟨r, hr, e⟩ := mem_span_singleton_iff_exists_mul.1 hn
  show y ∈ R ∧ ∃ j : ℕ, y ^ j ∈ _root_.Desingularization.LogRegularModels.spanIn R S
  refine ⟨hyR, n * m, ?_⟩
  rw [pow_mul, e, mul_pow]
  have h' := Submodule.smul_mem (Submodule.span R S) (⟨r ^ m, R.pow_mem hr m⟩ : R) hm
  rw [smul_eq_mul_coe] at h'
  exact h'

section
variable (X : ToricChart k K)

lemma laurentMonomial_add (a b : Fin X.dim → ℤ) : X.monomial (a + b) = X.monomial a * X.monomial b := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

lemma laurentMonomial_zero : X.monomial 0 = 1 := by
  simp only [ToricChart.monomial, ofAdd_zero, map_one, Units.val_one]

lemma laurentMonomial_ne_zero (a : Fin X.dim → ℤ) : X.monomial a ≠ 0 := by
  exact Units.ne_zero (X.monomialHom (Multiplicative.ofAdd a))

lemma laurentMonomial_neg (a : Fin X.dim → ℤ) : X.monomial (-a) = (X.monomial a)⁻¹ := by
  simp only [ToricChart.monomial, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]

lemma laurentMonomial_sub (a b : Fin X.dim → ℤ) : X.monomial (a - b) = X.monomial a / X.monomial b := by
  simp only [ToricChart.monomial, ofAdd_sub, map_div, Units.val_div_eq_div_val]

lemma laurentMonomial_nsmul (n : ℕ) (a : Fin X.dim → ℤ) : X.monomial (n • a) = X.monomial a ^ n := by
  simp only [ToricChart.monomial, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

lemma laurentMonomial_sum {ι : Type*} (s : Finset ι) (f : ι → Fin X.dim → ℤ) :
    X.monomial (∑ i ∈ s, f i) = ∏ i ∈ s, X.monomial (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.prod_empty, laurentMonomial_zero]
  · intro i t hi ih
    rw [Finset.sum_insert hi, Finset.prod_insert hi, laurentMonomial_add, ih]

lemma weight_add (a b : Fin X.dim → ℤ) : X.weight (a + b) = X.weight a + X.weight b := by
  exact map_add X.weightHom a b

lemma weight_sub (a b : Fin X.dim → ℤ) : X.weight (a - b) = X.weight a - X.weight b := by
  exact map_sub X.weightHom a b

lemma weight_neg (a : Fin X.dim → ℤ) : X.weight (-a) = -X.weight a := by
  exact map_neg X.weightHom a

lemma weight_zero : X.weight 0 = 0 := by
  exact map_zero X.weightHom

lemma weight_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℤ) (v : ι → Fin X.dim → ℤ) :
    X.weight (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * X.weight (v i) := by
  show X.weightHom (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * X.weightHom (v i)
  rw [map_sum]
  simp only [map_zsmul, smul_eq_mul]

lemma weight_single (j : Fin X.dim) : X.weight (Pi.single j 1) = X.coordWeight j := by
  simp [ToricChart.weight, ToricChart.weightHom, Pi.single_apply]

lemma mem_closure_of_weight_zero (hall : ∀ j : Fin X.dim, ∃ p ∈ X.exponentCone, X.weight p = -X.coordWeight j) (m : Fin X.dim → ℤ)
    (hm : X.weight m = 0) : m ∈ AddSubgroup.closure X.zeroWeightCone := by
  classical
  choose p hp hpw using hall
  obtain ⟨u, hu⟩ : ∃ u : Fin X.dim → ℤ, u = ∑ j, ((Pi.single j (1 : ℤ) : Fin X.dim → ℤ) + p j) := ⟨_, rfl⟩
  have hqc : ∀ j, ((Pi.single j (1 : ℤ) : Fin X.dim → ℤ) + p j) ∈ X.exponentCone := by
    intro j
    show ∀ i : Fin X.dim, (i : ℕ) < X.numPolynomialCoords → 0 ≤ ((Pi.single j (1 : ℤ) : Fin X.dim → ℤ) + p j) i
    intro i hi
    have h1 : 0 ≤ p j i := hp j i hi
    have h2 : (0 : ℤ) ≤ (Pi.single j (1 : ℤ) : Fin X.dim → ℤ) i := by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    rw [Pi.add_apply]; linarith
  have hqw : ∀ j, X.weight ((Pi.single j (1 : ℤ) : Fin X.dim → ℤ) + p j) = 0 := by
    intro j
    rw [weight_add, weight_single, hpw j]; ring
  have hq : ∀ j, ((Pi.single j (1 : ℤ) : Fin X.dim → ℤ) + p j) ∈ X.zeroWeightCone :=
    fun j => show _ ∈ X.exponentCone ∧ X.weight _ = 0 from ⟨hqc j, hqw j⟩
  have hu_mem : u ∈ AddSubgroup.closure X.zeroWeightCone := by
    rw [hu]; exact AddSubgroup.sum_mem _ (fun j _ => AddSubgroup.subset_closure (hq j))
  have hu_ge : ∀ i : Fin X.dim, (i : ℕ) < X.numPolynomialCoords → 1 ≤ u i := by
    intro i hi
    rw [hu, Finset.sum_apply]
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ c : Fin X.dim, (Pi.single c (1 : ℤ) : Fin X.dim → ℤ) i = 1 := by
      simp [Pi.single_apply]
    have h2 : 0 ≤ ∑ c : Fin X.dim, p c i := Finset.sum_nonneg (fun c _ => hp c i hi)
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ i : Fin X.dim, (m i).natAbs := ⟨_, rfl⟩
  have hwu : X.weight u = 0 := by
    rw [hu]
    show X.weightHom (∑ j, ((Pi.single j (1 : ℤ) : Fin X.dim → ℤ) + p j)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero (fun j _ => hqw j)
  have hmN : m + N • u ∈ X.zeroWeightCone := by
    show m + N • u ∈ X.exponentCone ∧ X.weight (m + N • u) = 0
    refine ⟨?_, ?_⟩
    · show ∀ i : Fin X.dim, (i : ℕ) < X.numPolynomialCoords → 0 ≤ (m + N • u) i
      intro i hi
      have h1 := hu_ge i hi
      have h2n : (m i).natAbs ≤ N := by
        rw [hN]
        exact Finset.single_le_sum (f := fun i => (m i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : ((m i).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast h2n
      have h3 : -(m i) ≤ ((m i).natAbs : ℤ) := by
        rw [Int.natCast_natAbs]; exact neg_le_abs (m i)
      have h4 : (0 : ℤ) ≤ N := Int.natCast_nonneg N
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      nlinarith
    · rw [weight_add, show X.weight (N • u) = N • X.weight u from map_nsmul X.weightHom N u, hwu, hm]
      simp
  have e : m = (m + N • u) - N • u := by abel
  rw [e]
  exact sub_mem (AddSubgroup.subset_closure hmN) (nsmul_mem hu_mem N)

end

section
variable {X : ToricChart k K} {Rt : Subalgebra k K} {Dt : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (Tt : ToricPoint X Rt Dt)

lemma exists_sub_of_mem_closure {g : Fin X.dim → ℤ} (hg : g ∈ AddSubgroup.closure (Tt.faceMonoid : Set (Fin X.dim → ℤ))) :
    ∃ a ∈ Tt.faceMonoid, ∃ b ∈ Tt.faceMonoid, g = a - b := by
  induction hg using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Tt.faceMonoid.zero_mem, (sub_zero x).symm⟩
  | zero => exact ⟨0, Tt.faceMonoid.zero_mem, 0, Tt.faceMonoid.zero_mem, (sub_zero 0).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', Tt.faceMonoid.add_mem ha ha', b + b', Tt.faceMonoid.add_mem hb hb', by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

lemma exists_coeffs_of_mem_closure {z : Fin X.dim → ℤ} (hz : z ∈ AddSubmonoid.closure (Tt.freeGenerator '' (Tt.freeCoords : Set (Fin X.dim)))) :
    ∃ c : Fin X.dim → ℤ, z = ∑ j ∈ Tt.freeCoords, c j • Tt.freeGenerator j := by
  classical
  induction hz using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨fun j' => if j' = j then 1 else 0, ?_⟩
    simp [ite_smul, Finset.mem_coe.1 hj]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', by simp [add_smul, Finset.sum_add_distrib]⟩

lemma exists_decomposition_of_weight_zero (hM : ∀ m, X.weight m = 0 → m ∈ AddSubgroup.closure X.zeroWeightCone) (m : Fin X.dim → ℤ) (hm : X.weight m = 0) :
    ∃ g ∈ AddSubgroup.closure (Tt.faceMonoid : Set (Fin X.dim → ℤ)), ∃ c : Fin X.dim → ℤ,
      m = g + ∑ j ∈ Tt.freeCoords, c j • Tt.freeGenerator j := by
  classical
  have key := hM m hm
  clear hm
  induction key using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubmonoid.mem_sup.1 (Tt.zeroWeightCone_subset hx)
    obtain ⟨c, rfl⟩ := exists_coeffs_of_mem_closure Tt hz
    exact ⟨y, AddSubgroup.subset_closure hy, c, rfl⟩
  | zero => exact ⟨0, AddSubgroup.zero_mem _, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, hg, c, rfl⟩ := hx
    obtain ⟨g', hg', c', rfl⟩ := hy
    refine ⟨g + g', AddSubgroup.add_mem _ hg hg', c + c', ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  | neg x _ hx =>
    obtain ⟨g, hg, c, rfl⟩ := hx
    refine ⟨-g, AddSubgroup.neg_mem _ hg, -c, ?_⟩
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_add]

end

end Desingularization.WeakFactorization.ToricDomination
