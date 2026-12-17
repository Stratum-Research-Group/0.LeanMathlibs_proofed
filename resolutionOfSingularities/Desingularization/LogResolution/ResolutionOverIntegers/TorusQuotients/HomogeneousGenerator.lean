import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitLocusBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset_spanIn_of_le {A R : Subalgebra k K} (h : A ≤ R) {X : Set K} : spanIn A X ⊆ spanIn R X := by
  intro x hx
  change x ∈ Submodule.span A X at hx
  change x ∈ Submodule.span R X
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ a b => exact add_mem a b
  | smul c y _ a =>
    change (c : K) * y ∈ _
    exact Submodule.smul_mem _ (⟨_, h c.2⟩ : R) a

theorem spanIn_eq_of_le_of_spanIn_eq {A R : Subalgebra k K} (h : A ≤ R) {X Y : Set K} (hXY : X ⊆ Y)
    (hs : spanIn A X = spanIn A Y) : spanIn R X = spanIn R Y := by
  unfold spanIn
  congr 1
  apply le_antisymm (Submodule.span_mono hXY)
  rw [Submodule.span_le]
  intro y hy
  have hy' : y ∈ spanIn A X := by
    rw [hs]
    exact Submodule.subset_span hy
  exact spanIn_subset_spanIn_of_le h hy'

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem algebraMap_mem_spanIn_image {R₀ : Subalgebra k K} {R : Subalgebra k K'} (hd : R₀ ≤ comapBase R) {S : Set K} {x : K}
    (hx : x ∈ spanIn R₀ S) : algebraMap K K' x ∈ spanIn R ((algebraMap K K') '' S) := by
  change x ∈ Submodule.span R₀ S at hx
  change _ ∈ Submodule.span R _
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ a b => rw [map_add]; exact add_mem a b
  | smul c y _ a =>
    have hc : algebraMap K K' (c : K) ∈ R := hd c.2
    change algebraMap K K' ((c : K) * y) ∈ _
    rw [map_mul]
    exact Submodule.smul_mem _ (⟨_, hc⟩ : R) a

theorem spanIn_image_spanIn_eq {R₀ : Subalgebra k K} {R : Subalgebra k K'} (hd : R₀ ≤ comapBase R) (S : Set K) :
    spanIn R ((algebraMap K K') '' spanIn R₀ S) = spanIn R ((algebraMap K K') '' S) := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact algebraMap_mem_spanIn_image hd hx
  · apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Submodule.subset_span hx, rfl⟩

theorem pullToExtension_eq_spanIn_singleton_of_div_mem (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) (J : IdealSheaf k K)
    {A₁ : Subalgebra k K} (hA₁X : spec A₁ ⊆ X) {S : Set K} (hS : ∀ R' ∈ spec A₁, J R' = spanIn R' S) {s : K}
    (hs : s ∈ S) {R : Subalgebra k K'} (hR : IsLocalSubalgebra R) (hA : A₁ ≤ comapBase (K := K) R)
    (hmul : ∀ t ∈ S, algebraMap K K' t / algebraMap K K' s ∈ R) (hs0 : s ≠ 0) :
    pullToExtension X J R = spanIn R {algebraMap K K' s} := by
  have hl := isLocalSubalgebra_comapBase (K := K) hR
  obtain ⟨R₁, ⟨hR₁A, hd⟩, -⟩ := hB.centre hl hA
  have e := setOf_exists_dominated_mem_eq hV hX J hl (hA₁X hR₁A) hd
  unfold pullToExtension
  rw [e, hS R₁ hR₁A, spanIn_image_spanIn_eq hd.1 S]
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    have hs0' : algebraMap K K' s ≠ 0 := (map_ne_zero _).2 hs0
    have ht' : algebraMap K K' t = (algebraMap K K' t / algebraMap K K' s) * algebraMap K K' s := by
      field_simp
    rw [SetLike.mem_coe, ht']
    exact Submodule.smul_mem _ (⟨_, hmul t ht⟩ : R) (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨s, hs, rfl⟩

theorem exists_homogeneous_generator_of_pullToExtension_eq (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} (J : IdealSheaf k K)
    (hJi : F.G.IsHomogeneousIdeal F.X J) {R₀ : Subalgebra k K'} (hl0 : IsLocalSubalgebra R₀) {a : K'} (ha : a ≠ 0)
    (hJ : pullToExtension F.X J R₀ = spanIn R₀ {a}) :
    ∃ (A₁ : Subalgebra k K) (S : Set K) (s : K), IsNormalAffineChart A₁ ∧ F.G.IsHomogeneous A₁ ∧ spec A₁ ⊆ F.X ∧
      A₁ ≤ comapBase (K := K) R₀ ∧ S.Finite ∧ (∀ f ∈ S, IsHomogeneous F.G f) ∧ (∀ R' ∈ spec A₁, J R' = spanIn R' S) ∧
      s ∈ S ∧ s ≠ 0 ∧ IsUnitIn R₀ (algebraMap K K' s / a) ∧ ∀ t ∈ S, algebraMap K K' t / algebraMap K K' s ∈ R₀ := by
  obtain ⟨t0, ⟨f, ⟨R₁, hR₁, hd₁, hf⟩, rfl⟩, hT, htu⟩ := exists_mem_spanIn_eq_singleton_isUnitIn_div hB hl0 ha hJ
  obtain ⟨A₁, hA₁c, hA₁i, hR₁A, hA₁X⟩ := F.inv R₁ hR₁
  obtain ⟨S₁, hS₁A, hS₁h, hS₁g⟩ := hJi A₁ hA₁c hA₁i hA₁X
  obtain ⟨S, hSS₁, hSf, hSspan⟩ := hB.fin_span (hB.chart hA₁c).1 hS₁A
  have hSg : ∀ R' ∈ spec A₁, J R' = spanIn R' S := fun R' hR' => by
    rw [hS₁g R' hR']
    exact (spanIn_eq_of_le_of_spanIn_eq (hB.spec_iff.1 hR').2.1 hSS₁ hSspan).symm
  have hA₁R₁ : A₁ ≤ R₁ := (hB.spec_iff.1 hR₁A).2.1
  have hA₁R₀ : A₁ ≤ comapBase (K := K) R₀ := hA₁R₁.trans hd₁.1
  have e0 := setOf_exists_dominated_mem_eq hV F.var J (isLocalSubalgebra_comapBase hl0) hR₁ hd₁
  rw [e0, hSg R₁ hR₁A, spanIn_image_spanIn_eq hd₁.1 S] at hT
  have hf0 : algebraMap K K' f ≠ 0 := fun h => htu.2.1 (by rw [h, zero_div])
  obtain ⟨_, ⟨s, hs, rfl⟩, hT2, hsu⟩ := exists_mem_spanIn_eq_singleton_isUnitIn_div hB hl0 hf0 hT
  have hs0' : algebraMap K K' s ≠ 0 := fun h => hsu.2.1 (by rw [h, zero_div])
  refine ⟨A₁, S, s, hA₁c, hA₁i, hA₁X, hA₁R₀, hSf, fun f hf => hS₁h f (hSS₁ hf), hSg, hs,
    fun h => hs0' (by rw [h, map_zero]), ?_, ?_⟩
  · have e : algebraMap K K' s / a = (algebraMap K K' s / algebraMap K K' f) * (algebraMap K K' f / a) := by
      field_simp
    rw [e]
    exact isUnitIn_mul hsu htu
  · intro t ht
    have hmem : algebraMap K K' t ∈ spanIn R₀ {algebraMap K K' s} := by
      rw [← hT2]
      exact Submodule.subset_span ⟨t, ht, rfl⟩
    obtain ⟨c, hc, hct⟩ := mem_spanIn_singleton_iff.1 hmem
    rw [hct, mul_div_cancel_right₀ _ hs0']
    exact hc

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus
