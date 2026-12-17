import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.KernelAndLocalization
section
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.mem_nonUnitsIn_localizationAt_iff {A' : Subalgebra Λ K} {q : Ideal A'} (hq : q.IsPrime) (a : A') :
    (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q) ↔ a ∈ q := by
  constructor
  · rintro ⟨-, hU⟩
    by_contra ha
    exact hU ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt A' q a.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A' q ha⟩
  · intro ha
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt A' q a.2, fun hU => ?_⟩
    obtain ⟨x, b, hb, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt A' q hq _ hU.2.2
    have hba : b = a * x := Subtype.ext (by
      show (b : K) = (a : K) * (x : K)
      rw [← e, ← mul_assoc, mul_inv_cancel₀ hU.2.1, one_mul])
    exact hb (hba ▸ q.mul_mem_right x ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.localizationAt_injective {A' : Subalgebra Λ K} {q₁ q₂ : Ideal A'} (h₁ : q₁.IsPrime) (h₂ : q₂.IsPrime)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q₂) : q₁ = q₂ := by
  ext a
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.mem_nonUnitsIn_localizationAt_iff h₁, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.mem_nonUnitsIn_localizationAt_iff h₂, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.localizationAt_antitone {A' : Subalgebra Λ K} {q₁ q₂ : Ideal A'} (h : q₁ ≤ q₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q₂ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q₁ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt
  apply Algebra.adjoin_mono
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨b, fun h' => hb (h h'), rfl⟩

end

section
variable {S' B : Type u} [CommRing S'] [CommRing B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.map_isPrime_of_ker_le {σ : S' →+* B} (hσ : Function.Surjective σ) {z : Ideal S'} (hz : z.IsPrime)
    (hk : RingHom.ker σ ≤ z) : (z.map σ).IsPrime :=
  Ideal.map_isPrime_of_surjective hσ hk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.comap_map_of_ker_le {σ : S' →+* B} (hσ : Function.Surjective σ) {z : Ideal S'} (hk : RingHom.ker σ ≤ z) :
    (z.map σ).comap σ = z := by
  rw [Ideal.comap_map_of_surjective σ hσ, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.map_injective_of_ker_le {σ : S' →+* B} (hσ : Function.Surjective σ) {z₁ z₂ : Ideal S'} (h₁ : RingHom.ker σ ≤ z₁)
    (h₂ : RingHom.ker σ ≤ z₂) (h : z₁.map σ = z₂.map σ) : z₁ = z₂ := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.comap_map_of_ker_le hσ h₁, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.comap_map_of_ker_le hσ h₂, h]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.chartEquation_mem {p n : ℕ} {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') {z : Ideal S'} (hp : (p : S') ∈ z)
    (hx : (∏ l, C'.coord l ^ C'.α l) ∈ z) : C'.equation p ∈ z := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation
  exact z.sub_mem hp (z.mul_mem_right _ hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.ker_le_of_mem {p n : ℕ} {S' B : Type u} [CommRing S'] [CommRing B] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') {σ : S' →+* B}
    (hk : RingHom.ker σ = Ideal.span {C'.equation p}) {z : Ideal S'} (hp : (p : S') ∈ z)
    (hx : (∏ l, C'.coord l ^ C'.α l) ∈ z) : RingHom.ker σ ≤ z := by
  rw [hk, Ideal.span_le, Set.singleton_subset_iff]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.chartEquation_mem C' hp hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.eq_localizationAt_map {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {S' : Type u} [CommRing S'] {A' R : Subalgebra Λ K}
    {σ' : S' →+* A'} (hσ : Function.Surjective σ') {z : Ideal S'} (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A')
    (hN : ∀ a : A', (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ↔ ∃ s ∈ z, σ' s = a) : R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (z.map σ') := by
  obtain ⟨q, hq, rfl⟩ := hR
  congr 1
  ext a
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.mem_nonUnitsIn_localizationAt_iff hq, hN, Ideal.mem_map_iff_of_surjective σ' hσ]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.KernelAndLocalization
