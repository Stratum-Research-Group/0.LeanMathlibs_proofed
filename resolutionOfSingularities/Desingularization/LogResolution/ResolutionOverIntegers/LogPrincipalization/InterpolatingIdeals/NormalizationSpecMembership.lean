import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ToroidalChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isNoetherianRing_of_isChartPoint [IsNoetherianRing k] [FaithfulSMul k K] (hB : ChartAxioms k) {R : Subalgebra k K} (hR : IsChartPoint R) :
    IsNoetherianRing R := by
  obtain ⟨A, hA, hRA⟩ := hR
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA.1
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hAR : A ≤ R := RadiusTorsor.le_of_mem_spec hRA
  obtain ⟨P, hP, -, -, hloc⟩ := hB.atPrime hAR hRA
  letI : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  exact IsLocalization.isNoetherianRing P.primeCompl R inferInstance

theorem exists_finset_spanIn_eq {R' : Subalgebra k K} [IsNoetherianRing R'] {S : Set K} (hS : S ⊆ R') :
    ∃ F : Finset K, (F : Set K) ⊆ S ∧ spanIn R' S = spanIn R' (F : Set K) := by
  have hfg : (Submodule.span R' S).FG := by
    let I : Ideal R' := Ideal.span {x : R' | (x : K) ∈ S}
    have hI : I.FG := IsNoetherian.noetherian I
    have hmap : Submodule.map (Algebra.linearMap R' K) I = Submodule.span R' S := by
      rw [Submodule.map_span]
      congr 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hS hx⟩, hx, rfl⟩
    rw [← hmap]
    exact Submodule.FG.map (Algebra.linearMap R' K) hI
  obtain ⟨F, hF, heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R') (M := K) S).1 hfg
  exact ⟨F, hF, by unfold spanIn; rw [heq]⟩

theorem mem_of_isIntegral_of_mem_spec_normalization [FaithfulSMul k K] {E R' : Subalgebra k K} (hR' : R' ∈ spec (normalization E)) :
    ∀ x : K, IsIntegral R' x → x ∈ R' := by
  obtain ⟨P, hP, rfl⟩ := hR'
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_localizationAt_of_isIntegral hP (fun x hx =>
    Algebra.subset_adjoin (RadiusTorsor.isIntegral_of_isIntegral_normalization hx))

theorem mem_spec_normalization_of_isUnitIn_mul_mem [FaithfulSMul k K] (hB : ChartAxioms k) {E D R' : Subalgebra k K} (hR' : R' ∈ spec (normalization E))
    (hDR : D ≤ R') (hnum : ∀ y ∈ E, ∃ d ∈ D, IsUnitIn R' d ∧ d * y ∈ D) : R' ∈ spec (normalization D) := by
  obtain ⟨hSl, hSlo⟩ := hB.spec_iff.1 hR'
  have hnorm := mem_of_isIntegral_of_mem_spec_normalization hR'
  set E' := Algebra.adjoin k ((E : Set K) ∪ D) with hE'
  have hDE : D ≤ E' := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hEE : E ≤ E' := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hE : ∀ y ∈ E', ∃ d, (d ∈ D ∧ IsUnitIn R' d) ∧ d * y ∈ D := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · obtain ⟨d, hd, hdU, hdx⟩ := hnum x hx
        exact ⟨d, ⟨hd, hdU⟩, hdx⟩
      · exact ⟨1, ⟨D.one_mem, isUnitIn_one R'⟩, by rw [one_mul]; exact hx⟩
    | algebraMap r => exact ⟨1, ⟨D.one_mem, isUnitIn_one R'⟩, by rw [one_mul]; exact D.algebraMap_mem r⟩
    | add x y _ _ hx hy =>
      obtain ⟨d₁, ⟨h₁D, h₁U⟩, h₁⟩ := hx
      obtain ⟨d₂, ⟨h₂D, h₂U⟩, h₂⟩ := hy
      refine ⟨d₁ * d₂, ⟨D.mul_mem h₁D h₂D, isUnitIn_mul h₁U h₂U⟩, ?_⟩
      have : d₁ * d₂ * (x + y) = d₂ * (d₁ * x) + d₁ * (d₂ * y) := by ring
      rw [this]
      exact D.add_mem (D.mul_mem h₂D h₁) (D.mul_mem h₁D h₂)
    | mul x y _ _ hx hy =>
      obtain ⟨d₁, ⟨h₁D, h₁U⟩, h₁⟩ := hx
      obtain ⟨d₂, ⟨h₂D, h₂U⟩, h₂⟩ := hy
      refine ⟨d₁ * d₂, ⟨D.mul_mem h₁D h₂D, isUnitIn_mul h₁U h₂U⟩, ?_⟩
      have : d₁ * d₂ * (x * y) = (d₁ * x) * (d₂ * y) := by ring
      rw [this]
      exact D.mul_mem h₁ h₂
  have hn := ToricExtensionLocalChart.exists_mul_mem_normalization_of_exists_mul_mem hDE (fun d => d ∈ D ∧ IsUnitIn R' d) ⟨D.one_mem, isUnitIn_one R'⟩
    (fun a b ha hb => ⟨D.mul_mem ha.1 hb.1, isUnitIn_mul ha.2 hb.2⟩) (fun a ha => ha.1) hE
  have hNE : normalization E ≤ normalization E' := RadiusTorsor.normalization_mono hEE
  rw [hB.spec_iff]
  refine ⟨hSl, RadiusTorsor.normalization_le_of_le hDR hnorm, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hSlo.2 x hx
  obtain ⟨d₁, ⟨h₁D, h₁U⟩, h₁⟩ := hn a (hNE ha)
  obtain ⟨d₂, ⟨h₂D, h₂U⟩, h₂⟩ := hn b (hNE hb)
  have hd₁ : d₁ ∈ normalization D := Algebra.subset_adjoin (isIntegral_algebraMap (R := D) (x := ⟨d₁, h₁D⟩))
  have hd₂ : d₂ ∈ normalization D := Algebra.subset_adjoin (isIntegral_algebraMap (R := D) (x := ⟨d₂, h₂D⟩))
  refine ⟨d₁ * a * d₂, Subalgebra.mul_mem _ h₁ hd₂, d₂ * b * d₁, Subalgebra.mul_mem _ h₂ hd₁,
    isUnitIn_mul (isUnitIn_mul h₂U hbU) h₁U, ?_⟩
  have := h₁U.2.1
  have := h₂U.2.1
  have := hbU.2.1
  field_simp

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
