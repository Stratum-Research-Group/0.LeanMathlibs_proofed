import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TubeOfBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.SupportRestriction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization (isUnitIn_of_le isUnitIn_mul eq_of_dominates_of_mem le_normalization)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem normalization_le {B R : Subalgebra k K} (hBR : B ≤ R) (hR : ∀ x : K, IsIntegral R x → x ∈ R) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B ≤ R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  apply hR
  letI : Algebra B R := (Subalgebra.inclusion hBR).toAlgebra
  haveI : IsScalarTower B R K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsIntegral.tower_top (A := R) (show IsIntegral B x from hx)

theorem inv_mem_of_dominates {R S : Subalgebra k K} (d : Dominates S R) {x : K} (hx : x ∈ R) (hx0 : x ≠ 0)
    (hxi : x⁻¹ ∈ S) : x⁻¹ ∈ R := by
  by_contra hn
  exact (d.2 ⟨hx, fun h => hn h.2.2⟩).2 ⟨d.1 hx, hx0, hxi⟩

theorem localizationAt_le_of_dominates {A R S : Subalgebra k K} {q : Ideal A} (hA : A ≤ R) (d : Dominates S (localizationAt A q))
    (d' : Dominates S R) : localizationAt A q ≤ R := by
  unfold localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hA hx
  · exact inv_mem_of_dominates d' (hA b.2) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb)
      (d.1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A q hb))

theorem le_of_mem_normalizedBlowup_of_dominates {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} {S : Subalgebra k K} [IsLocalRing S]
    {R₁ R₂ : Subalgebra k K} (h₁ : R₁ ∈ normalizedBlowup X J) (h₂ : R₂ ∈ normalizedBlowup X J)
    (n₂ : ∀ x : K, IsIntegral R₂ x → x ∈ R₂) (d₁ : Dominates S R₁) (d₂ : Dominates S R₂) : R₁ ≤ R₂ := by
  obtain ⟨R₀, hR₀, j₁, hj₁, hj₁0, A₁, hA₁, ⟨q₁, -, hq₁⟩, e₁⟩ := h₁
  obtain ⟨R₀', hR₀', j₂, hj₂, hj₂0, A₂, hA₂, hR₂A, e₂⟩ := h₂
  have hdS₁ : Dominates S R₀ := ⟨e₁.1.trans d₁.1, fun x hx => d₁.2 (e₁.2 hx)⟩
  have hdS₂ : Dominates S R₀' := ⟨e₂.1.trans d₂.1, fun x hx => d₂.2 (e₂.2 hx)⟩
  have hR : R₀' = R₀ := eq_of_dominates_of_mem hX hR₀' hR₀ hdS₂ hdS₁
  rw [hR] at hA₂ hj₂ e₂
  have hA₂R : A₂ ≤ R₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.le_of_mem_spec hR₂A
  have hA₁R : A₁ ≤ R₁ := by rw [hq₁]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt A₁ q₁
  have m₂ : ∀ f ∈ J R₀, f / j₂ ∈ R₂ := fun f hf => hA₂R (by
    rw [hA₂]; exact le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have m₁ : ∀ f ∈ J R₀, f / j₁ ∈ R₁ := fun f hf => hA₁R (by
    rw [hA₁]; exact le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have h21 : j₂ / j₁ ∈ R₂ := by
    have := inv_mem_of_dominates d₂ (m₂ j₁ hj₁) (div_ne_zero hj₁0 hj₂0)
      (by rw [inv_div]; exact d₁.1 (m₁ j₂ hj₂))
    rwa [inv_div] at this
  have hB : Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j₁) '' J R₀) ≤ R₂ := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact e₂.1 hx
    · have e : f / j₁ = f / j₂ * (j₂ / j₁) := by field_simp
      show f / j₁ ∈ R₂
      rw [e]; exact mul_mem (m₂ f hf) h21
  have hA₁2 : A₁ ≤ R₂ := by rw [hA₁]; exact normalization_le hB n₂
  rw [hq₁] at d₁ ⊢
  exact localizationAt_le_of_dominates hA₁2 d₁ d₂

theorem eq_of_mem_normalizedBlowup_of_dominates {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} {S : Subalgebra k K} [IsLocalRing S]
    {R₁ R₂ : Subalgebra k K} (h₁ : R₁ ∈ normalizedBlowup X J) (h₂ : R₂ ∈ normalizedBlowup X J)
    (n₁ : ∀ x : K, IsIntegral R₁ x → x ∈ R₁) (n₂ : ∀ x : K, IsIntegral R₂ x → x ∈ R₂)
    (d₁ : Dominates S R₁) (d₂ : Dominates S R₂) : R₁ = R₂ :=
  le_antisymm (le_of_mem_normalizedBlowup_of_dominates hX h₁ h₂ n₂ d₁ d₂) (le_of_mem_normalizedBlowup_of_dominates hX h₂ h₁ n₁ d₂ d₁)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.SupportRestriction
