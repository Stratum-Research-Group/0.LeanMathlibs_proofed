import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwaySubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationAwayRange
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToroidalChartOfLocalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationAwayRangeSupplement
open scoped BigOperators

section

universe u

variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_localization_away_range_eq {S : Type u} [CommRing S] (σ : S →+* K) {A : Subalgebra k K} {s : K} (hs : s ∈ A) (hs0 : s ≠ 0)
    (hσ : Set.range σ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A s : Set K)) (T₀ : S) (hT0 : σ T₀ ≠ 0) :
    ∃ σ' : Localization.Away T₀ →+* K, (∀ x, σ' (algebraMap S _ x) = σ x) ∧
      σ' (IsLocalization.Away.invSelf T₀) * σ T₀ = 1 ∧
      (∃ m : ℕ, s ^ m * σ T₀ ∈ A ∧ Set.range σ' = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A (s * (s ^ m * σ T₀)) : Set K)) := by
  have hu : IsUnit (σ T₀) := isUnit_iff_ne_zero.2 hT0
  let σ' : Localization.Away T₀ →+* K := IsLocalization.Away.lift (S := Localization.Away T₀) T₀ hu
  have hσ' : ∀ x, σ' (algebraMap S _ x) = σ x := fun x => IsLocalization.Away.lift_eq T₀ hu x
  have hgA : σ T₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A s := by
    rw [← SetLike.mem_coe, ← hσ]
    exact ⟨T₀, rfl⟩
  obtain ⟨m, hm, heq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_away_away_eq hs hgA hs0 hT0
  have hinv : σ' (IsLocalization.Away.invSelf T₀) * σ T₀ = 1 := by
    rw [← hσ', ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  refine ⟨σ', hσ', hinv, m, hm, ?_⟩
  ext y
  rw [SetLike.mem_coe, ← heq, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k).mem_away hgA hT0]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers T₀) z
    refine ⟨n, ?_⟩
    have := congrArg σ' hz
    simp only [map_mul, hσ', map_pow] at this
    rw [mul_comm, this, ← SetLike.mem_coe, ← hσ]
    exact ⟨x, rfl⟩
  · rintro ⟨n, hn⟩
    rw [← SetLike.mem_coe, ← hσ] at hn
    obtain ⟨x, hx⟩ := hn
    refine ⟨algebraMap S _ x * (IsLocalization.Away.invSelf T₀) ^ n, ?_⟩
    rw [map_mul, hσ', hx, map_pow]
    calc σ T₀ ^ n * y * σ' (IsLocalization.Away.invSelf T₀) ^ n
        = (σ' (IsLocalization.Away.invSelf T₀) * σ T₀) ^ n * y := by ring
      _ = y := by rw [hinv, one_pow, one_mul]

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationAwayRangeSupplement
