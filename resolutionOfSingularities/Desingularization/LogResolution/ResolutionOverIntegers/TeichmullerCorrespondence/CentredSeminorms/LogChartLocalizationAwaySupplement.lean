import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAwaySupplement
section
universe u

section
variable {p : ℕ} {n n₀ : ℕ} {S : Type u} {S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.equation_chartTilt_eq_map (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (C₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'') (f : S' →+* S'') :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C₂).equation p = f ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).equation p) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart, map_sub, map_natCast, map_zero, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.finiteType_algebraMap_localizationAway (h : S') : (algebraMap S' (Localization.Away h)).FiniteType :=
  haveI := IsLocalization.Away.finitePresentation (S := Localization.Away h) h
  RingHom.finiteType_algebraMap.2 inferInstance
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {S' : Type u} [CommRing S']

variable {A' : Subalgebra Λ K} (σ' : S' →+* A') (h : S') (h0 : ((σ' h : A') : K) ≠ 0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.disjoint_powers_of_not_mem (z : Ideal S') (hz : z.IsPrime) (hh : h ∉ z) : Disjoint (Submonoid.powers h : Set S') z := by
  rw [Set.disjoint_left]; rintro _ ⟨k, rfl⟩ hk; exact hh (hz.mem_of_pow_mem k hk)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mul_mem_nonUnitsIn {R : Subalgebra Λ K} {a b : K} (ha : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R) (hb : b ∈ R) : a * b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R := by
  refine ⟨mul_mem ha.1 hb, fun hu => ha.2 ⟨ha.1, left_ne_zero_of_mul hu.2.1, ?_⟩⟩
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hu.2.1
  have : a⁻¹ = b * (a * b)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hb0, mul_one]
  rw [this]; exact mul_mem hb hu.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mem_nonUnitsIn_iff_exists_mem_map_localizationAway {R : Subalgebra Λ K} (z : Ideal S') (hsurj : Function.Surjective σ')
    (hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((σ' h : A') : K))
    (hiff : ∀ a : A', (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ↔ ∃ s ∈ z, σ' s = a) :
    ∀ a : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A' ((σ' h : A') : K), (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ↔
      ∃ s ∈ z.map (algebraMap S' (Localization.Away h)), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift σ' h h0 s = a := by
  intro a
  constructor
  · intro ha
    obtain ⟨x, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_surjective σ' h h0 hsurj a
    obtain ⟨s, k, -, e2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.exists_localizationAwayLift_mul_pow_eq σ' h h0 x
    have hs : ((σ' s : A') : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R := e2 ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mul_mem_nonUnitsIn ha (pow_mem hu.1 k)
    obtain ⟨s₀, hs₀, e₀⟩ := (hiff (σ' s)).1 hs
    refine ⟨IsLocalization.mk' _ s₀ (⟨h ^ k, k, rfl⟩ : Submonoid.powers h), ?_, ?_⟩
    · rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers h)]
      exact ⟨(⟨s₀, hs₀⟩, ⟨h ^ k, k, rfl⟩), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mk_pow_mul_algebraMap_pow h s₀ k⟩
    · apply Subtype.ext
      have e3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_mul_pow_eq σ' h h0 _ s₀ k (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mk_pow_mul_algebraMap_pow h s₀ k)
      rw [e₀, ← e2] at e3
      exact mul_right_cancel₀ (pow_ne_zero k h0) e3
  · rintro ⟨s, hs, rfl⟩
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers h)] at hs
    obtain ⟨⟨⟨s₀, hs₀⟩, ⟨m, k, rfl⟩⟩, e⟩ := hs
    have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift_mul_pow_eq σ' h h0 s s₀ k e
    have h1 := (hiff (σ' s₀)).2 ⟨s₀, hs₀, rfl⟩
    have : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.localizationAwayLift σ' h h0 s : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A' _) : K) = ((σ' s₀ : A') : K) * (((σ' h : A') : K))⁻¹ ^ k := by
      rw [← e2, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k h0), mul_one]
    rw [this]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mul_mem_nonUnitsIn h1 (pow_mem hu.2.2 k)
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAwaySupplement
