import Desingularization.SemistableReduction.LogChartAlgebra.StratumFiniteness
import Desingularization.SemistableReduction.LogChartAlgebra.AwayLocalization
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
namespace BoundaryComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isU_of_le {R S : Subalgebra k K} (h : R ≤ S) {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

lemma isU_left_of_isU_mul {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : Desingularization.LogRegularModels.IsUnitIn R (x * y)) :
    Desingularization.LogRegularModels.IsUnitIn R x := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h.2.1
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [e]; exact R.mul_mem hy h.2.2

lemma spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn S T := by
  suffices H : ∀ x, x ∈ Submodule.span R T → x ∈ Desingularization.LogRegularModels.spanIn S T from fun x hx => H x hx
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact (Submodule.span S T).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span S T).add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact mul_mem_spanIn (h r.2) hx

lemma spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) :
    Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn S T := by
  apply Set.Subset.antisymm
  · intro x hx
    exact (Submodule.span_le.mpr (spanIn_subset_spanIn_of_le h T)) hx
  · exact spanIn_mono Submodule.subset_span

lemma coe_mem_spanIn_image_of_mem_span {A : Subalgebra k K} {S : Set A} {z : A} (h : z ∈ Ideal.span S) :
    (z : K) ∈ Desingularization.LogRegularModels.spanIn A ((↑) '' S) := by
  have e1 : Submodule.span A ((↑) '' S : Set K) = (Submodule.span A S).map (Algebra.linearMap A K) := by
    rw [Submodule.map_span]; congr 1
  have h2 : (z : K) ∈ (Submodule.span A S).map (Algebra.linearMap A K) :=
    Submodule.mem_map.mpr ⟨z, h, by simp⟩
  rw [← e1] at h2
  exact h2

lemma rad_subset_rad_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : Desingularization.LogRegularModels.radical R T ⊆ Desingularization.LogRegularModels.radical S T := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, spanIn_subset_spanIn_of_le h T hn⟩

lemma rad_subset_rad_of_subset {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') : Desingularization.LogRegularModels.radical R T ⊆ Desingularization.LogRegularModels.radical R T' := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hf, n, spanIn_mono h hn⟩

lemma mem_rad_iff_mem_radical_span {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) (z : R) :
    (z : K) ∈ Desingularization.LogRegularModels.radical R T ↔ z ∈ (Ideal.span {x : R | (x : K) ∈ T}).radical := by
  have hTi : T = (↑) '' {x : R | (x : K) ∈ T} := by
    ext t; constructor
    · intro ht; exact ⟨⟨t, hT ht⟩, ht, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, mem_ideal_span_of_mem_spanIn ?_⟩
    rw [← hTi]; simpa using hn
  · rintro ⟨n, hn⟩
    refine ⟨z.2, n, ?_⟩
    have := coe_mem_spanIn_image_of_mem_span hn
    rw [← hTi] at this; simpa using this

lemma spanIn_rad_subset_rad {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.radical R T) ⊆ Desingularization.LogRegularModels.radical R T := by
  suffices H : ∀ x, x ∈ Submodule.span R (Desingularization.LogRegularModels.radical R T) → x ∈ Desingularization.LogRegularModels.radical R T from fun x hx => H x hx
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨R.zero_mem, 1, by rw [pow_one]; exact (Submodule.span R T).zero_mem⟩
  | add x y _ _ hx hy =>
    have h1 := (mem_rad_iff_mem_radical_span hT ⟨x, hx.1⟩).mp hx
    have h2 := (mem_rad_iff_mem_radical_span hT ⟨y, hy.1⟩).mp hy
    exact (mem_rad_iff_mem_radical_span hT (⟨x, hx.1⟩ + ⟨y, hy.1⟩)).mpr (Ideal.add_mem _ h1 h2)
  | smul r x _ hx =>
    have h1 := (mem_rad_iff_mem_radical_span hT ⟨x, hx.1⟩).mp hx
    rw [Subalgebra.smul_def]
    exact (mem_rad_iff_mem_radical_span hT (r * ⟨x, hx.1⟩)).mpr (Ideal.mul_mem_left _ r h1)

lemma eq_zero_of_isU_zpow {R : Subalgebra k K} {g : K} (hg : g ∈ R) (hg0 : g ≠ 0) (hgU : ¬ Desingularization.LogRegularModels.IsUnitIn R g)
    {n : ℤ} (h : Desingularization.LogRegularModels.IsUnitIn R (g ^ n)) : n = 0 := by
  rcases n with n | n
  · rcases n with _ | n
    · rfl
    · exfalso; apply hgU
      have e : g ^ (Int.ofNat (n + 1)) = g * g ^ n := by
        rw [Int.ofNat_eq_natCast, zpow_natCast, pow_succ, mul_comm]
      rw [e] at h
      exact isU_left_of_isU_mul hg (R.pow_mem hg n) h
  · exfalso; apply hgU
    have e : g ^ (Int.negSucc n) = (g * g ^ n)⁻¹ := by
      rw [zpow_negSucc, pow_succ, mul_comm]
    rw [e] at h
    have h2 := isUnit_inv h
    rw [inv_inv] at h2
    exact isU_left_of_isU_mul hg (R.pow_mem hg n) h2
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isU_pow {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnit_one R
  | succ n ih => rw [pow_succ]; exact isUnit_mul ih hx

lemma laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : LogCharts.laurentMonomial e (n • a) = LogCharts.laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, laurentMonomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

lemma isU_div_of_isU_div_of_isU_div {R : Subalgebra k K} {y c e : K} (hc : c ≠ 0) (he : e ≠ 0) (h1 : Desingularization.LogRegularModels.IsUnitIn R (y / c))
    (h2 : Desingularization.LogRegularModels.IsUnitIn R (e / c)) : Desingularization.LogRegularModels.IsUnitIn R (y / e) := by
  have h3 := isUnit_div h1 h2
  have e3 : y / c / (e / c) = y / e := by field_simp
  rwa [e3] at h3

lemma isU_of_isU_div_of_isU {R : Subalgebra k K} {y e : K} (he : e ≠ 0) (h1 : Desingularization.LogRegularModels.IsUnitIn R (y / e)) (h2 : Desingularization.LogRegularModels.IsUnitIn R e) :
    Desingularization.LogRegularModels.IsUnitIn R y := by
  have h3 := isUnit_mul h1 h2
  rwa [div_mul_cancel₀ _ he] at h3

lemma isLocalSubalgebra_of_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {V : Desingularization.LogRegularModels.Model k K} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) {R : Subalgebra k K}
    (hR : R ∈ V) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hVv hR
  exact (hB.spec_iff.mp hRA).1

lemma pull_eq_spanIn_pull_of_le (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {X V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hπ₀ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀) (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hOv : LiesOver V X)
    {R η : Subalgebra k K} (hR : R ∈ V) (hη : η ∈ V) (hRη : R ≤ η) :
    Desingularization.LogRegularModels.pullback X π₀ η = Desingularization.LogRegularModels.spanIn η (Desingularization.LogRegularModels.pullback X π₀ R) := by
  obtain ⟨R₀, hR₀X, hRR₀⟩ := hOv R hR
  obtain ⟨B, -, hR₀B, hBX⟩ := hV.pt hX hR₀X
  have hLR := isLocalSubalgebra_of_mem hB hV hVv hR
  have hLη := isLocalSubalgebra_of_mem hB hV hVv hη
  have hBR₀ : B ≤ R₀ := (hB.spec_iff.mp hR₀B).2.1
  have hBη : B ≤ η := fun x hx => hRη (hRR₀.1 (hBR₀ hx))
  obtain ⟨R₂, ⟨hR₂B, hηR₂⟩, -⟩ := hB.centre hLη hBη
  have hBR₂ : B ≤ R₂ := (hB.spec_iff.mp hR₂B).2.1
  have hR₀R₂ : R₀ ≤ R₂ := by
    intro z hz
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.mp hR₀B).2.2 z hz
    have hbU2 : Desingularization.LogRegularModels.IsUnitIn R₂ b := by
      by_contra hn
      have h1 : b ∈ Desingularization.LogRegularModels.nonUnits η := hηR₂.2 ⟨hBR₂ hb, hn⟩
      exact h1.2 (isU_of_le hRη (isU_of_le hRR₀.1 hbU))
    rw [div_eq_mul_inv]; exact R₂.mul_mem (hBR₂ ha) hbU2.2.2
  have e1 := hI.pull_at (J := π₀) hX (hBX hR₂B) hLη hηR₂
  have e2 := hI.pull_at (J := π₀) hX hR₀X hLR hRR₀
  have e3 := hI.gen hX hπ₀ hR₀X (hBX hR₂B) hR₀R₂
  rw [e1, e2, e3, spanIn_spanIn_of_le hηR₂.1, spanIn_spanIn_of_le hRη]

lemma mem_mono_pull_of_le (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {X V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hπ₀ : Desingularization.LogRegularModels.IsCoherentIdeal X π₀) (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hOv : LiesOver V X)
    {R η : Subalgebra k K} (hR : R ∈ V) (hη : η ∈ V) (hRη : R ≤ η) {m : K}
    (hm : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R) : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) η := by
  refine ⟨hRη hm.1, hm.2.1, ?_⟩
  rw [pull_eq_spanIn_pull_of_le hB hV hI hX hπ₀ hVv hOv hR hη hRη]
  have hmη : ({m} : Set K) ⊆ η := by
    intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hRη hm.1
  intro f hf
  exact spanIn_rad_subset_rad hmη (spanIn_mono (fun g hg => rad_subset_rad_of_le hRη _ (hm.2.2 hg)) hf)

lemma ord_eq_zero_of_isU {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn ξ x) : ord π ξ x = 0 := by
  unfold ord
  split_ifs with h
  · obtain ⟨g, hg, hgU, -, hxg⟩ := h.choose_spec
    have hg0 : g ^ h.choose ≠ 0 := zpow_ne_zero _ hg.2.1
    have h1 := isUnit_div hx hxg
    have e1 : x / (x / g ^ h.choose) = g ^ h.choose := by field_simp [hx.2.1]
    rw [e1] at h1
    exact eq_zero_of_isU_zpow hg.1 hg.2.1 hgU h1
  · rfl

lemma isU_of_ord_eq_zero {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hξ : IsBoundaryComponent π ξ) {x : K} (hx : x ∈ Desingularization.LogRegularModels.monomials π ξ)
    (h0 : ord π ξ x = 0) : Desingularization.LogRegularModels.IsUnitIn ξ x := by
  obtain ⟨-, g, hg, hgU, hall⟩ := hξ
  obtain ⟨n, hn⟩ := hall x hx
  have h : ∃ n : ℤ, ∃ g ∈ Desingularization.LogRegularModels.monomials π ξ, ¬ Desingularization.LogRegularModels.IsUnitIn ξ g ∧ (∀ m ∈ Desingularization.LogRegularModels.monomials π ξ, ∃ n : ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n)) ∧
      Desingularization.LogRegularModels.IsUnitIn ξ (x / g ^ n) := ⟨n, g, hg, hgU, hall, by rw [zpow_natCast]; exact hn⟩
  unfold ord at h0
  rw [dif_pos h] at h0
  obtain ⟨g', -, -, -, hxg⟩ := h.choose_spec
  rw [h0, zpow_zero, div_one] at hxg
  exact hxg
end
end BoundaryComponents
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
