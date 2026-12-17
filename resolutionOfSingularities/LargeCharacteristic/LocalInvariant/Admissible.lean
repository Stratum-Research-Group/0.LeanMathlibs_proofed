import LargeCharacteristic.LocalInvariant.CharSystem
import LargeCharacteristic.LocalInvariant.AdmissibleFacts
import LargeCharacteristic.LocalInvariant.AdmissibleIndependence

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

namespace LocalInvariant

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem isReductionProjection_of_admissible (hD : IsClassDD D) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ) {ι : Type*} [Fintype ι]
    {x : ι → D} (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f)
    {c : ι → MvPowerSeries σ (ResidueField D)} {C : Centre σ (ResidueField D)}
    (h : f.Admissible c C) : IsReductionProjection D φ := by
  exact admissibleFacts_isReductionProjection hD hφ hx hf h

theorem exists_admissible_one (hD : IsClassDD D) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ) {ι : Type*}
    [Fintype ι] {x : ι → D} (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f) :
    ∃ c : ι → MvPowerSeries σ (ResidueField D),
      f.Admissible c (Centre.standard (fun _ => (1 : ℝ)) fun _ => zero_le_one) := by
  exact admissibleFacts_admissible_one hφ hf

theorem exists_weightedProjection_of_admissible {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ) {ι : Type*} [Fintype ι]
    {x : ι → D} (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f)
    {c : ι → MvPowerSeries σ (ResidueField D)} {C : Centre σ (ResidueField D)}
    (h : f.Admissible c C) :
    ∃ (F : WeightedProjection D) (e : σ ≃ Fin F.n), (∀ s, F.w (e s) = C.w s) ∧
      Ideal.span (Set.range F.x) = Ideal.span (Set.range fun i => x i - φ (c i)) ∧
      (∀ a : ℝ, (F.centre.ideal a).map F.φ = (C.ideal a).map φ) ∧
      F.centre.plusIdeal.map F.φ = C.plusIdeal.map φ := by
  exact admissibleFacts_exists_weightedProjection hφ hx hf h

theorem exists_admissible_of_weightedProjection (hD : IsClassDD D) (F : WeightedProjection D)
    (hrat : ∀ s, ∃ q : ℚ, F.w s = q) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ) {ι : Type*}
    [Fintype ι] {x : ι → D} (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f) :
    ∃ (c : ι → MvPowerSeries σ (ResidueField D)) (C : Centre σ (ResidueField D)),
      f.Admissible c C ∧ (∃ e : Fin F.n ≃ σ, ∀ s, C.w (e s) = F.w s) ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 →
        Ideal.span (Set.range fun i => x i - φ (c i)) ⊔ (C.ideal a).map φ = F.ideal a :=
  admissibleIndependence_main hD F hφ hx hf

theorem weightedProjection_radical_ideal_one (hD : IsClassDD D) (F : WeightedProjection D) :
    (Ideal.span (Set.range F.x) ⊔ F.centre.plusIdeal.map F.φ).IsPrime ∧
      (F.ideal 1).radical = Ideal.span (Set.range F.x) ⊔ F.centre.plusIdeal.map F.φ := by
  exact admissibleFacts_radical F

end LocalInvariant

end LargeCharacteristic

end
