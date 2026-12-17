import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricStrataFinite
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
namespace MonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

lemma isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {x : K} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

lemma isUnitIn_of_mul_left {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) :
    IsUnitIn R x := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h.2.1
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [e]; exact R.mul_mem hy h.2.2

lemma spanIn_subset_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : spanIn R T ⊆ spanIn S T := by
  suffices H : ∀ x, x ∈ Submodule.span R T → x ∈ spanIn S T from fun x hx => H x hx
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact (Submodule.span S T).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span S T).add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact mul_mem_spanIn (h r.2) hx

lemma spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) :
    spanIn S (spanIn R T) = spanIn S T := by
  apply Set.Subset.antisymm
  · intro x hx
    exact (Submodule.span_le.mpr (spanIn_subset_of_le h T)) hx
  · exact spanIn_mono Submodule.subset_span

lemma coe_mem_spanIn_of_mem_span {A : Subalgebra k K} {S : Set A} {z : A} (h : z ∈ Ideal.span S) :
    (z : K) ∈ spanIn A ((↑) '' S) := by
  have e1 : Submodule.span A ((↑) '' S : Set K) = (Submodule.span A S).map (Algebra.linearMap A K) := by
    rw [Submodule.map_span]; congr 1
  have h2 : (z : K) ∈ (Submodule.span A S).map (Algebra.linearMap A K) :=
    Submodule.mem_map.mpr ⟨z, h, by simp⟩
  rw [← e1] at h2
  exact h2

lemma radicalIn_subset_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : radicalIn R T ⊆ radicalIn S T := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, spanIn_subset_of_le h T hn⟩

lemma radicalIn_subset_of_subset {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') : radicalIn R T ⊆ radicalIn R T' := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hf, n, spanIn_mono h hn⟩

lemma mem_radicalIn_iff_mem_radical_span {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) (z : R) :
    (z : K) ∈ radicalIn R T ↔ z ∈ (Ideal.span {x : R | (x : K) ∈ T}).radical := by
  have hTi : T = (↑) '' {x : R | (x : K) ∈ T} := by
    ext t; constructor
    · intro ht; exact ⟨⟨t, hT ht⟩, ht, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, mem_span_of_mem_spanIn ?_⟩
    rw [← hTi]; simpa using hn
  · rintro ⟨n, hn⟩
    refine ⟨z.2, n, ?_⟩
    have := coe_mem_spanIn_of_mem_span hn
    rw [← hTi] at this; simpa using this

lemma spanIn_radicalIn_subset {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : spanIn R (radicalIn R T) ⊆ radicalIn R T := by
  suffices H : ∀ x, x ∈ Submodule.span R (radicalIn R T) → x ∈ radicalIn R T from fun x hx => H x hx
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨R.zero_mem, 1, by rw [pow_one]; exact (Submodule.span R T).zero_mem⟩
  | add x y _ _ hx hy =>
    have h1 := (mem_radicalIn_iff_mem_radical_span hT ⟨x, hx.1⟩).mp hx
    have h2 := (mem_radicalIn_iff_mem_radical_span hT ⟨y, hy.1⟩).mp hy
    exact (mem_radicalIn_iff_mem_radical_span hT (⟨x, hx.1⟩ + ⟨y, hy.1⟩)).mpr (Ideal.add_mem _ h1 h2)
  | smul r x _ hx =>
    have h1 := (mem_radicalIn_iff_mem_radical_span hT ⟨x, hx.1⟩).mp hx
    rw [Subalgebra.smul_def]
    exact (mem_radicalIn_iff_mem_radical_span hT (r * ⟨x, hx.1⟩)).mpr (Ideal.mul_mem_left _ r h1)

lemma eq_zero_of_isUnitIn_zpow {R : Subalgebra k K} {g : K} (hg : g ∈ R) (hg0 : g ≠ 0) (hgU : ¬ IsUnitIn R g)
    {n : ℤ} (h : IsUnitIn R (g ^ n)) : n = 0 := by
  rcases n with n | n
  · rcases n with _ | n
    · rfl
    · exfalso; apply hgU
      have e : g ^ (Int.ofNat (n + 1)) = g * g ^ n := by
        rw [Int.ofNat_eq_natCast, zpow_natCast, pow_succ, mul_comm]
      rw [e] at h
      exact isUnitIn_of_mul_left hg (R.pow_mem hg n) h
  · exfalso; apply hgU
    have e : g ^ (Int.negSucc n) = (g * g ^ n)⁻¹ := by
      rw [zpow_negSucc, pow_succ, mul_comm]
    rw [e] at h
    have h2 := isUnitIn_inv h
    rw [inv_inv] at h2
    exact isUnitIn_of_mul_left hg (R.pow_mem hg n) h2
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

lemma isUnitIn_pow {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hx

lemma monomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (n • a) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, monomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, monomial_add, ih, pow_succ]

lemma isUnitIn_div_of_isUnitIn_div_common {R : Subalgebra k K} {y c e : K} (hc : c ≠ 0) (he : e ≠ 0) (h1 : IsUnitIn R (y / c))
    (h2 : IsUnitIn R (e / c)) : IsUnitIn R (y / e) := by
  have h3 := isUnitIn_div h1 h2
  have e3 : y / c / (e / c) = y / e := by field_simp
  rwa [e3] at h3

lemma isUnitIn_of_isUnitIn_div {R : Subalgebra k K} {y e : K} (he : e ≠ 0) (h1 : IsUnitIn R (y / e)) (h2 : IsUnitIn R e) :
    IsUnitIn R y := by
  have h3 := isUnitIn_mul h1 h2
  rwa [div_mul_cancel₀ _ he] at h3

lemma isLocalSubalgebra_of_mem (hB : ChartAxioms k) (hV : VarietyProperties k) {V : PointSpace k K} (hVv : IsNormalVariety V) {R : Subalgebra k K}
    (hR : R ∈ V) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hVv hR
  exact (hB.spec_iff.mp hRA).1

lemma pullback_eq_spanIn_pullback_of_le (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X V : PointSpace k K} {π₀ : IdealSheaf k K}
    (hX : IsNormalVariety X) (hπ₀ : IsCoherentIdeal X π₀) (hVv : IsNormalVariety V) (hOv : LiesOver V X)
    {R η : Subalgebra k K} (hR : R ∈ V) (hη : η ∈ V) (hRη : R ≤ η) :
    pullback X π₀ η = spanIn η (pullback X π₀ R) := by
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
    have hbU2 : IsUnitIn R₂ b := by
      by_contra hn
      have h1 : b ∈ nonUnitsIn η := hηR₂.2 ⟨hBR₂ hb, hn⟩
      exact h1.2 (isUnitIn_of_le hRη (isUnitIn_of_le hRR₀.1 hbU))
    rw [div_eq_mul_inv]; exact R₂.mul_mem (hBR₂ ha) hbU2.2.2
  have e1 := hI.pull_at (J := π₀) hX (hBX hR₂B) hLη hηR₂
  have e2 := hI.pull_at (J := π₀) hX hR₀X hLR hRR₀
  have e3 := hI.gen hX hπ₀ hR₀X (hBX hR₂B) hR₀R₂
  rw [e1, e2, e3, spanIn_spanIn_of_le hηR₂.1, spanIn_spanIn_of_le hRη]

lemma mem_boundaryMonoid_pullback_of_le (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X V : PointSpace k K} {π₀ : IdealSheaf k K}
    (hX : IsNormalVariety X) (hπ₀ : IsCoherentIdeal X π₀) (hVv : IsNormalVariety V) (hOv : LiesOver V X)
    {R η : Subalgebra k K} (hR : R ∈ V) (hη : η ∈ V) (hRη : R ≤ η) {m : K}
    (hm : m ∈ boundaryMonoid (pullback X π₀) R) : m ∈ boundaryMonoid (pullback X π₀) η := by
  refine ⟨hRη hm.1, hm.2.1, ?_⟩
  rw [pullback_eq_spanIn_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR hη hRη]
  have hmη : ({m} : Set K) ⊆ η := by
    intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hRη hm.1
  intro f hf
  exact spanIn_radicalIn_subset hmη (spanIn_mono (fun g hg => radicalIn_subset_of_le hRη _ (hm.2.2 hg)) hf)

lemma ord_eq_zero_of_isUnitIn {π : IdealSheaf k K} {ξ : Subalgebra k K} {x : K} (hx : IsUnitIn ξ x) : ord π ξ x = 0 := by
  unfold ord
  split_ifs with h
  · obtain ⟨g, hg, hgU, -, hxg⟩ := h.choose_spec
    have hg0 : g ^ h.choose ≠ 0 := zpow_ne_zero _ hg.2.1
    have h1 := isUnitIn_div hx hxg
    have e1 : x / (x / g ^ h.choose) = g ^ h.choose := by field_simp [hx.2.1]
    rw [e1] at h1
    exact eq_zero_of_isUnitIn_zpow hg.1 hg.2.1 hgU h1
  · rfl

lemma isUnitIn_of_ord_eq_zero {π : IdealSheaf k K} {ξ : Subalgebra k K} (hξ : IsBoundaryComponent π ξ) {x : K} (hx : x ∈ boundaryMonoid π ξ)
    (h0 : ord π ξ x = 0) : IsUnitIn ξ x := by
  obtain ⟨-, g, hg, hgU, hall⟩ := hξ
  obtain ⟨n, hn⟩ := hall x hx
  have h : ∃ n : ℤ, ∃ g ∈ boundaryMonoid π ξ, ¬ IsUnitIn ξ g ∧ (∀ m ∈ boundaryMonoid π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      IsUnitIn ξ (x / g ^ n) := ⟨n, g, hg, hgU, hall, by rw [zpow_natCast]; exact hn⟩
  unfold ord at h0
  rw [dif_pos h] at h0
  obtain ⟨g', -, -, -, hxg⟩ := h.choose_spec
  rw [h0, zpow_zero, div_one] at hxg
  exact hxg
end
end MonomialCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
