import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapSubalgebraSpanRadical
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']

noncomputable abbrev equivMapSubalgebra (e : L ≃ₐ[Λ] L') (R : Subalgebra Λ L) : R ≃ₐ[Λ] mapSubalgebra e R :=
  Subalgebra.equivMapOfInjective R (e : L →ₐ[Λ] L') e.injective

theorem coe_equivMapSubalgebra_apply (e : L ≃ₐ[Λ] L') (R : Subalgebra Λ L) (x : R) : ((equivMapSubalgebra e R x : mapSubalgebra e R) : L') = e (x : L) := rfl

theorem coe_equivMapSubalgebra_symm_apply (e : L ≃ₐ[Λ] L') (R : Subalgebra Λ L) (y : mapSubalgebra e R) : (((equivMapSubalgebra e R).symm y : R) : L) = e.symm (y : L') := by
  apply e.injective
  rw [e.apply_symm_apply, ← coe_equivMapSubalgebra_apply, AlgEquiv.apply_symm_apply]

theorem mapSubalgebra_localizationAt (e : L ≃ₐ[Λ] L') (A : Subalgebra Λ L) (p : Ideal A) :
    mapSubalgebra e (localizationAt A p) = localizationAt (mapSubalgebra e A) (p.comap ((equivMapSubalgebra e A).symm : mapSubalgebra e A →+* A)) := by
  unfold localizationAt mapSubalgebra
  rw [AlgHom.map_adjoin]
  congr 1
  rw [Set.image_union]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨equivMapSubalgebra e A b, ?_, ?_⟩
    · rw [Ideal.mem_comap]
      simpa using hb
    · rw [coe_equivMapSubalgebra_apply]
      simp [map_inv₀]
  · rintro ⟨b', hb', rfl⟩
    refine ⟨_, ⟨(equivMapSubalgebra e A).symm b', ?_, rfl⟩, ?_⟩
    · rw [Ideal.mem_comap] at hb'
      exact hb'
    · show e ((((equivMapSubalgebra e A).symm b' : A) : L))⁻¹ = (b' : L')⁻¹
      rw [map_inv₀, coe_equivMapSubalgebra_symm_apply, e.apply_symm_apply]

theorem mapSubalgebra_mem_spec_mapSubalgebra (e : L ≃ₐ[Λ] L') {A R : Subalgebra Λ L} (h : R ∈ spec A) : mapSubalgebra e R ∈ spec (mapSubalgebra e A) := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨_, Ideal.IsPrime.comap _, mapSubalgebra_localizationAt e A p⟩

theorem spec_mapSubalgebra (e : L ≃ₐ[Λ] L') (A : Subalgebra Λ L) : spec (mapSubalgebra e A) = mapSubalgebra e '' spec A := by
  ext S
  constructor
  · intro hS
    have h := mapSubalgebra_mem_spec_mapSubalgebra e.symm hS
    rw [mapSubalgebra_symm_mapSubalgebra] at h
    refine ⟨_, h, ?_⟩
    have := mapSubalgebra_symm_mapSubalgebra e.symm S
    rwa [AlgEquiv.symm_symm] at this
  · rintro ⟨R, hR, rfl⟩
    exact mapSubalgebra_mem_spec_mapSubalgebra e hR

theorem normalization_eq_self_of_isNormalAffineChart {A : Subalgebra Λ L} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A = A := by
  apply le_antisymm _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.le_normalization A)
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  exact hA.2.2 x hx

theorem isNormalAffineChart_mapSubalgebra (e : L ≃ₐ[Λ] L') {A : Subalgebra Λ L} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (mapSubalgebra e A) := by
  refine ⟨hA.1.map _, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, b, hb, hb0, hx⟩ := hA.2.1 (e.symm x)
    refine ⟨e a, (apply_mem_mapSubalgebra_iff e).2 ha, e b, (apply_mem_mapSubalgebra_iff e).2 hb, by simpa using hb0, ?_⟩
    rw [← map_div₀, ← hx]
    simp
  · have h := IsIntegral.map_of_comp_eq ((equivMapSubalgebra e A).symm : mapSubalgebra e A →+* A) (e.symm : L' →+* L) ?_ hx
    · exact (mem_mapSubalgebra_iff e).2 (hA.2.2 _ h)
    · ext y
      simp only [RingHom.comp_apply]
      exact coe_equivMapSubalgebra_symm_apply e A y

theorem isCentredAt_mapSubalgebra (e : L ≃ₐ[Λ] L') {w : LocalSeminorm Λ L} {w' : LocalSeminorm Λ L'} (hR : w'.R = mapSubalgebra e w.R)
    (hv : ∀ y ∈ w.R, w.v y = w'.v (e y)) {R : Subalgebra Λ L} (hc : w.IsCentredAt R) : w'.IsCentredAt (mapSubalgebra e R) := by
  refine ⟨hR ▸ mapSubalgebra_mono e hc.1, fun f hf => ?_⟩
  obtain ⟨g, hg, rfl⟩ := hf
  have h := hc.2 g hg
  change w'.v (e g) ≤ 1 ∧ (w'.v (e g) < 1 ↔ ¬ IsUnitIn (mapSubalgebra e R) (e g))
  rw [← hv g (hc.1 hg), isUnitIn_mapSubalgebra_apply_iff]
  exact h

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
