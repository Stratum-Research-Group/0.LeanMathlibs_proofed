import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.StrictNormalCrossingsSlice
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x y : K} : x ∈ spanIn R {y} ↔ ∃ c ∈ R, x = c * y := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, c.2, by simp [Algebra.smul_def]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, by simp [Algebra.smul_def]⟩

theorem isUnitIn_div_of_spanIn_singleton_eq {R : Subalgebra k K} {x y : K} (hy : y ≠ 0) (h : spanIn R {x} = spanIn R {y}) :
    IsUnitIn R (x / y) := by
  have hx : x ∈ spanIn R {y} := by
    rw [← h]
    exact Submodule.subset_span rfl
  have hy' : y ∈ spanIn R {x} := by
    rw [h]
    exact Submodule.subset_span rfl
  obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton_iff.1 hx
  obtain ⟨d, hd, hd'⟩ := mem_spanIn_singleton_iff.1 hy'
  have h1 : d * c = 1 := by
    have h2 : y * (d * c) = y * 1 := by
      rw [mul_one]
      calc y * (d * c) = d * (c * y) := by ring
        _ = y := hd'.symm
    exact mul_left_cancel₀ hy h2
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h1
  rw [mul_div_cancel_right₀ _ hy]
  refine ⟨hc, hc0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left h1]
  exact hd

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {a : K} (ha : IsUnitIn R a) : IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem exists_mem_spanIn_eq_singleton_isUnitIn_div [FaithfulSMul k K] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {T : Set K} {a : K}
    (ha : a ≠ 0) (h : spanIn R T = spanIn R {a}) : ∃ t ∈ T, spanIn R T = spanIn R {t} ∧ IsUnitIn R (t / a) := by
  obtain ⟨t, ht, -, hT⟩ := hB.gen_of_princ hR ha h
  exact ⟨t, ht, hT, isUnitIn_div_of_spanIn_singleton_eq ha (hT.symm.trans h)⟩

theorem isLocalSubalgebra_of_mem_normalizedBlowup [FaithfulSMul k K] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K}
    (h : R ∈ normalizedBlowup W J) : IsLocalSubalgebra R := by
  obtain ⟨_, _, _, _, _, A, _, hRA, _⟩ := h
  exact (hB.spec_iff.1 hRA).1

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem isUnitIn_comapBase_iff {R' : Subalgebra k K'} {x : K} : IsUnitIn (comapBase (K := K) R') x ↔ IsUnitIn R' (algebraMap K K' x) := by
  unfold IsUnitIn
  change (algebraMap K K' x ∈ R' ∧ _ ∧ algebraMap K K' x⁻¹ ∈ R') ↔ _
  rw [map_inv₀, map_ne_zero]

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates C B) (h2 : Dominates B A) : Dominates C A :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dominates_comapBase {R' R0 : Subalgebra k K'} (h : Dominates R' R0) :
    Dominates (comapBase (K := K) R') (comapBase (K := K) R0) := by
  refine ⟨fun _ hx => h.1 hx, ?_⟩
  rintro f ⟨hf, hnu⟩
  have h0 : algebraMap K K' f ∈ nonUnitsIn R0 := ⟨hf, fun hu => hnu (isUnitIn_comapBase_iff.2 hu)⟩
  exact ⟨h.1 hf, fun hu => (h.2 h0).2 (isUnitIn_comapBase_iff.1 hu)⟩

theorem isLocalSubalgebra_comapBase {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (comapBase (K := K) R') := by
  intro x hx
  rcases h _ hx with h1 | h1
  · exact Or.inl (isUnitIn_comapBase_iff.2 h1)
  · right
    rw [isUnitIn_comapBase_iff, map_sub, map_one]
    exact h1

theorem setOf_exists_dominated_mem_eq (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) (J : IdealSheaf k K) {R : Subalgebra k K'}
    (hl : IsLocalSubalgebra (comapBase (K := K) R)) {R1 : Subalgebra k K} (hR1 : R1 ∈ X) (hd : Dominates (comapBase (K := K) R) R1) :
    {f | ∃ R2 ∈ X, Dominates (comapBase (K := K) R) R2 ∧ f ∈ J R2} = J R1 := by
  ext f
  constructor
  · rintro ⟨R2, h2, hd2, hf⟩
    rw [hV.dom_eq hX h2 hR1 hl hd2 hd] at hf
    exact hf
  · intro hf
    exact ⟨R1, hR1, hd, hf⟩

theorem exists_pullToExtension_eq_spanIn_of_dominates (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) (J : IdealSheaf k K) {R R0 : Subalgebra k K'}
    (hlR : IsLocalSubalgebra R) (hl0 : IsLocalSubalgebra R0) (hdom : Dominates R R0) {c : K'} (hc : c ≠ 0)
    (hJ : pullToExtension X J R0 = spanIn R0 {c}) :
    ∃ f : K, pullToExtension X J R = spanIn R {algebraMap K K' f} ∧ IsUnitIn R0 (algebraMap K K' f / c) := by
  obtain ⟨t, ⟨f, ⟨R1, hR1, hd1, hf⟩, rfl⟩, hT, htu⟩ := exists_mem_spanIn_eq_singleton_isUnitIn_div hB hl0 hc hJ
  refine ⟨f, ?_, htu⟩
  have hdR : Dominates (comapBase (K := K) R) R1 := dominates_trans (dominates_comapBase hdom) hd1
  have e := setOf_exists_dominated_mem_eq hV hX J (isLocalSubalgebra_comapBase hlR) hR1 hdR
  have e0 := setOf_exists_dominated_mem_eq hV hX J (isLocalSubalgebra_comapBase hl0) hR1 hd1
  unfold pullToExtension
  rw [e0] at hT
  rw [e]
  unfold spanIn at hT ⊢
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    have hx0 : x ∈ spanIn R0 {algebraMap K K' f} := by
      unfold spanIn
      rw [← hT]
      exact Submodule.subset_span hx
    obtain ⟨d, hd, rfl⟩ := mem_spanIn_singleton_iff.1 hx0
    exact mem_spanIn_singleton_iff.2 ⟨d, hdom.1 hd, rfl⟩
  · rw [Submodule.span_le]
    rintro x rfl
    exact Submodule.subset_span ⟨f, hf, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus
