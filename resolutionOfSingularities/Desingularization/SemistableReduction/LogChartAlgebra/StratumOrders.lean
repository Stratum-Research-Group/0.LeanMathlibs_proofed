import Desingularization.SemistableReduction.LogChartAlgebra.LocalToricStructure
import Desingularization.SemistableReduction.LogChartAlgebra.VarietyCharts
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasics
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_spanIn_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn ξ S := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have : (r • a : K) = ((⟨r, h r.2⟩ : ξ) • a) := rfl
    rw [this]; exact Submodule.smul_mem _ _ ha

theorem radical_subset_radical_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} : Desingularization.LogRegularModels.radical R S ⊆ Desingularization.LogRegularModels.radical ξ S := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, spanIn_subset_spanIn_of_le h hn⟩

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {m z : K} : z ∈ Desingularization.LogRegularModels.spanIn R {m} ↔ ∃ r : R, (r : K) * m = z := by
  unfold Desingularization.LogRegularModels.spanIn
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  rfl

theorem add_mem_radical {R : Subalgebra k K} {m x y : K} (hm : m ∈ R) (hx : x ∈ Desingularization.LogRegularModels.radical R {m}) (hy : y ∈ Desingularization.LogRegularModels.radical R {m}) :
    x + y ∈ Desingularization.LogRegularModels.radical R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  obtain ⟨hyR, b, hb⟩ := hy
  set I : Ideal R := Ideal.span {(⟨m, hm⟩ : R)}
  have key : ∀ (z : K) (hz : z ∈ R) (n : ℕ), z ^ n ∈ Desingularization.LogRegularModels.spanIn R {m} → (⟨z, hz⟩ : R) ^ n ∈ I := by
    intro z hz n hn
    obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff.1 hn
    refine Ideal.mem_span_singleton'.2 ⟨r, Subtype.ext ?_⟩
    simp [hr]
  have h1 : (⟨x, hxR⟩ : R) ∈ I.radical := ⟨a, key x hxR a ha⟩
  have h2 : (⟨y, hyR⟩ : R) ∈ I.radical := ⟨b, key y hyR b hb⟩
  obtain ⟨n, hn⟩ := I.radical.add_mem h1 h2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨R.add_mem hxR hyR, n, mem_spanIn_singleton_iff.2 ⟨r, ?_⟩⟩
  have := congrArg Subtype.val hr
  simpa using this

theorem mul_mem_radical {R : Subalgebra k K} {m x : K} (r : R) (hx : x ∈ Desingularization.LogRegularModels.radical R {m}) : (r : K) * x ∈ Desingularization.LogRegularModels.radical R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  refine ⟨R.mul_mem r.2 hxR, a, ?_⟩
  obtain ⟨s, hs⟩ := mem_spanIn_singleton_iff.1 ha
  refine mem_spanIn_singleton_iff.2 ⟨r ^ a * s, ?_⟩
  rw [mul_pow, ← hs]; push_cast; ring

theorem spanIn_subset_radical {R : Subalgebra k K} {m : K} (hm : m ∈ R) {S : Set K} (hS : S ⊆ Desingularization.LogRegularModels.radical R {m}) :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.radical R {m} := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact ⟨R.zero_mem, 1, by simp [Desingularization.LogRegularModels.spanIn]⟩
  | add a b _ _ ha hb => exact add_mem_radical hm ha hb
  | smul r a _ ha => exact mul_mem_radical r ha

theorem mem_radical_of_mem_radical_mul {R : Subalgebra k K} {m f : K} (r : K) (hr : r ∈ R) (h : f ∈ Desingularization.LogRegularModels.radical R {r * m}) : f ∈ Desingularization.LogRegularModels.radical R {m} := by
  obtain ⟨hf, n, hn⟩ := h
  obtain ⟨s, hs⟩ := mem_spanIn_singleton_iff.1 hn
  exact ⟨hf, n, mem_spanIn_singleton_iff.2 ⟨s * ⟨r, hr⟩, by rw [← hs]; push_cast; ring⟩⟩

theorem isUnitIn_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) : Desingularization.LogRegularModels.IsUnitIn ξ f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem isPoint_of_mem {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := NormalVarietyProperties.exists_chart_of_mem_variety hW hR
  exact ⟨A, hA, hRA⟩

section
variable {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}

theorem isIdeal_pull (hI : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ W) : Desingularization.LogRegularModels.IsCoherentIdeal W (Desingularization.LogRegularModels.pullback X π₀) :=
  (hI.pull_idl hG.1 (NormalizedBlowupModelProperties.isOpenSubspace_self hG.2.2.1) hG.2.2.2.1 hG.2.1).1

theorem pull_subset (hI : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ W) {R : Subalgebra k K} (hR : R ∈ W) :
    Desingularization.LogRegularModels.pullback X π₀ R ⊆ R :=
  NormalizedBlowupModelProperties.subset_of_isIdealSheaf (NormalizedBlowupModelProperties.isOpenSubspace_self hG.2.2.1) (isIdeal_pull hI hG) hR

theorem one_mem_mono (hI : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ W) {R : Subalgebra k K} (hR : R ∈ W) :
    (1 : K) ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨pull_subset hI hG hR hf, 1, mem_spanIn_singleton_iff.2 ⟨⟨f, pull_subset hI hG hR hf⟩, by simp⟩⟩⟩

theorem mem_mono_of_le (hI : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ W) {R ξ : Subalgebra k K} (hR : R ∈ W)
    (hξ : ξ ∈ W) (h : R ≤ ξ) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R) : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) ξ := by
  refine ⟨h hm.1, hm.2.1, ?_⟩
  rw [hI.gen hG.2.2.1 (isIdeal_pull hI hG) hR hξ h]
  exact spanIn_subset_radical (h hm.1) (fun f hf => radical_subset_radical_of_le h (hm.2.2 hf))

theorem mem_mono_of_dominates (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) {V : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ V) {R R' : Subalgebra k K}
    (hR : R ∈ V) (hL' : IsLocalSubalgebra R') (hd : Desingularization.LogRegularModels.Dominates R' R) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R) :
    m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R' := by
  obtain ⟨R₀, hR₀, hd0⟩ := hG.2.2.2.1 R hR
  have hL := NormalVarietyProperties.isLocalSubalgebra_of_mem_variety hB hG.2.2.1 hR
  have e1 : Desingularization.LogRegularModels.pullback X π₀ R = Desingularization.LogRegularModels.spanIn R (π₀ R₀) := hI.pull_at hG.1 hR₀ hL hd0
  have e2 : Desingularization.LogRegularModels.pullback X π₀ R' = Desingularization.LogRegularModels.spanIn R' (π₀ R₀) := hI.pull_at hG.1 hR₀ hL' (NormalVarietyProperties.dominates_trans hd hd0)
  refine ⟨hd.1 hm.1, hm.2.1, ?_⟩
  rw [e2]
  refine spanIn_subset_radical (hd.1 hm.1) (fun f hf => radical_subset_radical_of_le hd.1 (hm.2.2 ?_))
  rw [e1]; exact Submodule.subset_span hf
end

theorem mul_mem_mono {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R) (hm' : m' ∈ Desingularization.LogRegularModels.monomials π R) :
    m * m' ∈ Desingularization.LogRegularModels.monomials π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hm.2.2 hf
  obtain ⟨-, b, hb⟩ := hm'.2.2 hf
  obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff.1 ha
  obtain ⟨s, hs⟩ := mem_spanIn_singleton_iff.1 hb
  exact ⟨hfR, a + b, mem_spanIn_singleton_iff.2 ⟨r * s, by rw [pow_add, ← hr, ← hs]; push_cast; ring⟩⟩

theorem div_mem_monomials_of_mem {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R) (hm' : m' ∈ Desingularization.LogRegularModels.monomials π R)
    (hd : m / m' ∈ R) : m / m' ∈ Desingularization.LogRegularModels.monomials π R := by
  refine ⟨hd, div_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  have h := hm.2.2 hf
  have e : m = m' * (m / m') := by field_simp [hm'.2.1]
  rw [e] at h
  exact mem_radical_of_mem_radical_mul m' hm'.1 h

theorem components_eq_of_mem_of_mem (hB : SubalgebraSpectrumProperties k) {W W' : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hW' : Desingularization.LogRegularModels.IsNormalVariety W') {π : Desingularization.LogRegularModels.IdealSheaf k K}
    {R : Subalgebra k K} (hR : R ∈ W) (hR' : R ∈ W') : components W π R = components W' π R := by
  ext ξ
  simp only [components]; show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  constructor
  · rintro ⟨h1, h2, h3⟩
    have := (NormalVarietyProperties.mem_spec_iff_mem_variety_and_le hB hW' hR').1 ((NormalVarietyProperties.mem_spec_iff_mem_variety_and_le hB hW hR).2 ⟨h1, h2⟩)
    exact ⟨this.1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have := (NormalVarietyProperties.mem_spec_iff_mem_variety_and_le hB hW hR).1 ((NormalVarietyProperties.mem_spec_iff_mem_variety_and_le hB hW' hR').2 ⟨h1, h2⟩)
    exact ⟨this.1, h2, h3⟩

section
variable (hL : LocalToricStructure k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hP : IsPoint ξ) (hC : IsBoundaryComponent π ξ)
include hL hP hC

theorem ord_unit_mul {u : K} (hu : Desingularization.LogRegularModels.IsUnitIn ξ u) (x : K) : ord π ξ (u * x) = ord π ξ x :=
  (hL.ordF K π ξ hP hC).2 u hu x

theorem ord_div {m m' : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π ξ) (hm' : m' ∈ Desingularization.LogRegularModels.monomials π ξ) :
    ord π ξ (m / m') = ord π ξ m - ord π ξ m' :=
  ((hL.ordF K π ξ hP hC).1 m hm m' hm').2.1

theorem ord_mul {m m' : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π ξ) (hm' : m' ∈ Desingularization.LogRegularModels.monomials π ξ) :
    ord π ξ (m * m') = ord π ξ m + ord π ξ m' :=
  ((hL.ordF K π ξ hP hC).1 m hm m' hm').1

theorem ord_one (h1 : (1 : K) ∈ Desingularization.LogRegularModels.monomials π ξ) : ord π ξ 1 = 0 :=
  ((hL.ordF K π ξ hP hC).1 1 h1 1 h1).2.2.2.2 ⟨ξ.one_mem, one_ne_zero, by simpa using ξ.one_mem⟩

theorem ord_nonneg {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π ξ) : 0 ≤ ord π ξ m :=
  ((hL.ordF K π ξ hP hC).1 m hm m hm).2.2.1

theorem ord_eq_of_isUnit_div {a b : K} (hb : b ≠ 0) (h : Desingularization.LogRegularModels.IsUnitIn ξ (a / b)) : ord π ξ a = ord π ξ b := by
  have := ord_unit_mul hL hP hC h b
  rwa [div_mul_cancel₀ a hb] at this
end

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices
