import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAway
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

section

theorem isPartOfRegularSystemOfParameters_iff {A : Type u} [CommRing A] [IsLocalRing A] {s : ℕ} (x : Fin s → A) : IsPartOfRegularSystemOfParameters x ↔
    (∀ l, x l ∈ maximalIdeal A) ∧
    ∀ c : Fin s → A, ∑ l, c l * x l ∈ maximalIdeal A ^ 2 → ∀ l, c l ∈ maximalIdeal A := by
  have sum_smul_cot : ∀ (h : ∀ l, x l ∈ maximalIdeal A) (c : Fin s → A),
      ∑ l, residue A (c l) • (maximalIdeal A).toCotangent ⟨x l, h l⟩ =
      (maximalIdeal A).toCotangent ⟨∑ l, c l * x l, Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (h l)⟩ := by
    intro h c
    have e1 : ∀ l, residue A (c l) • (maximalIdeal A).toCotangent ⟨x l, h l⟩ =
        (maximalIdeal A).toCotangent (c l • ⟨x l, h l⟩) := fun l => by
      rw [map_smul]; exact algebraMap_smul (ResidueField A) (c l) _
    simp only [e1, ← map_sum]
    congr 1
    ext
    simp [smul_eq_mul]
  constructor
  · rintro ⟨h, hli⟩
    refine ⟨h, fun c hc l => ?_⟩
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun l => residue A (c l)) (by rw [sum_smul_cot h c, Ideal.toCotangent_eq_zero]; exact hc) l
    exact (residue_eq_zero_iff _).1 this
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    choose c hcg using fun l => residue_surjective (R := A) (g l)
    have hg' : g = fun l => residue A (c l) := funext fun l => (hcg l).symm
    subst hg'
    rw [sum_smul_cot h c, Ideal.toCotangent_eq_zero] at hg
    exact (residue_eq_zero_iff _).2 (hc c hg l)

theorem isPartOfRegularSystemOfParameters_map_ringEquiv {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] (e : A ≃+* B) {s : ℕ}
    {x : Fin s → A} (hx : IsPartOfRegularSystemOfParameters x) : IsPartOfRegularSystemOfParameters (fun l => e (x l)) := by
  have hx0 : IsPartOfRegularSystemOfParameters (fun l => x l * 1) := by
    simp only [mul_one]
    exact hx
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

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway
