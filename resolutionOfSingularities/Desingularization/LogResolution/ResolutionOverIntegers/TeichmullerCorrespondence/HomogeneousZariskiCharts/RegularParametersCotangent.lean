import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ChartRingNormality
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

section
variable {A : Type u} [CommRing A] [IsLocalRing A]

theorem sum_residue_smul_toCotangent {s : ℕ} (x : Fin s → A) (h : ∀ l, x l ∈ maximalIdeal A) (c : Fin s → A) :
    ∑ l, residue A (c l) • (maximalIdeal A).toCotangent ⟨x l, h l⟩ =
      (maximalIdeal A).toCotangent ⟨∑ l, c l * x l, Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (h l)⟩ := by
  have e1 : ∀ l, residue A (c l) • (maximalIdeal A).toCotangent ⟨x l, h l⟩ =
      (maximalIdeal A).toCotangent (c l • ⟨x l, h l⟩) := fun l => by
    rw [map_smul]; exact algebraMap_smul (ResidueField A) (c l) _
  simp only [e1, ← map_sum]
  congr 1
  ext
  simp [smul_eq_mul]

theorem isPartOfRegularSystemOfParameters_iff {s : ℕ} (x : Fin s → A) : IsPartOfRegularSystemOfParameters x ↔ (∀ l, x l ∈ maximalIdeal A) ∧
    ∀ c : Fin s → A, ∑ l, c l * x l ∈ maximalIdeal A ^ 2 → ∀ l, c l ∈ maximalIdeal A := by
  constructor
  · rintro ⟨h, hli⟩
    refine ⟨h, fun c hc l => ?_⟩
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun l => residue A (c l)) (by rw [sum_residue_smul_toCotangent x h c, Ideal.toCotangent_eq_zero]; exact hc) l
    exact (residue_eq_zero_iff _).1 this
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    choose c hcg using fun l => residue_surjective (R := A) (g l)
    have hg' : g = fun l => residue A (c l) := funext fun l => (hcg l).symm
    subst hg'
    rw [sum_residue_smul_toCotangent x h c, Ideal.toCotangent_eq_zero] at hg
    exact (residue_eq_zero_iff _).2 (hc c hg l)

theorem isPartOfRegularSystemOfParameters_map_ringEquiv {B : Type u} [CommRing B] [IsLocalRing B] (e : A ≃+* B) {s : ℕ} {x : Fin s → A}
    (hx : IsPartOfRegularSystemOfParameters x) : IsPartOfRegularSystemOfParameters (fun l => e (x l)) := by
  rw [isPartOfRegularSystemOfParameters_iff] at hx ⊢
  obtain ⟨h, hc⟩ := hx
  have hm : ∀ y : A, e y ∈ maximalIdeal B ↔ y ∈ maximalIdeal A := fun y => by
    rw [← map_ringEquiv_maximalIdeal e, Ideal.mem_map_of_equiv]
    exact ⟨fun ⟨z, hz, hze⟩ => e.injective hze ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
  have hm2 : ∀ y : A, e y ∈ maximalIdeal B ^ 2 ↔ y ∈ maximalIdeal A ^ 2 := fun y => by
    rw [← map_ringEquiv_maximalIdeal e, ← Ideal.map_pow, Ideal.mem_map_of_equiv]
    exact ⟨fun ⟨z, hz, hze⟩ => e.injective hze ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
  refine ⟨fun l => (hm _).2 (h l), fun c' hc' l => ?_⟩
  have key : e (∑ l, e.symm (c' l) * x l) = ∑ l, c' l * e (x l) := by simp [map_sum]
  have := hc (fun l => e.symm (c' l)) ((hm2 _).1 (key ▸ hc')) l
  simpa using (hm _).2 this
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_span_coe_of_mem_span_singleton {R : Subalgebra k K} {a b : R} (h : a ∈ Ideal.span {b}) :
    (a : K) ∈ Submodule.span R {(b : K)} := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [Submodule.mem_span_singleton]
  exact ⟨c, by simp [Subalgebra.smul_def]⟩

theorem spanIn_singleton_eq_of_span_eq {R : Subalgebra k K} {a b : R} (h : Ideal.span {a} = Ideal.span {b}) :
    spanIn R {(a : K)} = spanIn R {(b : K)} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact mem_span_coe_of_mem_span_singleton (h ▸ Ideal.mem_span_singleton_self a)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact mem_span_coe_of_mem_span_singleton (h.symm ▸ Ideal.mem_span_singleton_self b)
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing
