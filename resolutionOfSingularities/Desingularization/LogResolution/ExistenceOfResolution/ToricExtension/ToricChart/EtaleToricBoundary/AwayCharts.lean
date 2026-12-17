import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.KernelUnits
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwaySubalgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.AwayCharts
open scoped BigOperators
section
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_localization_away_chart {S : Type u} [CommRing S] (σ : S →+* K) {A : Subalgebra k K} {s : K} (hs : s ∈ A) (hs0 : s ≠ 0)
    (hσ : Set.range σ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A s : Set K)) (T₀ : S) (hT0 : σ T₀ ≠ 0) (F t c : S) (htT : T₀ = t * c)
    (hF : σ F = 0) (hker : ∀ x, σ x = 0 → t * x ∈ Ideal.span {F}) :
    ∃ σ' : Localization.Away T₀ →+* K, (∀ x, σ' (algebraMap S _ x) = σ x) ∧
      (∃ m : ℕ, s ^ m * σ T₀ ∈ A ∧ Set.range σ' = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A (s * (s ^ m * σ T₀)) : Set K)) ∧
      RingHom.ker σ' = Ideal.span {algebraMap S (Localization.Away T₀) F} := by
  have hu : IsUnit (σ T₀) := isUnit_iff_ne_zero.2 hT0
  let σ' : Localization.Away T₀ →+* K := IsLocalization.Away.lift (S := Localization.Away T₀) T₀ hu
  have hσ' : ∀ x, σ' (algebraMap S _ x) = σ x := fun x => IsLocalization.Away.lift_eq T₀ hu x
  have hgA : σ T₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A s := by
    rw [← SetLike.mem_coe, ← hσ]
    exact ⟨T₀, rfl⟩
  obtain ⟨m, hm, heq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_away_away_eq hs hgA hs0 hT0
  have hinv : σ' (IsLocalization.Away.invSelf T₀) * σ T₀ = 1 := by
    rw [← hσ', ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  refine ⟨σ', hσ', ⟨m, hm, ?_⟩, ?_⟩
  · ext y
    rw [SetLike.mem_coe, ← heq, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k).mem_away hgA hT0]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers T₀) z
      refine ⟨n, ?_⟩
      have h := congrArg σ' hz
      simp only [map_mul, hσ', map_pow] at h
      rw [mul_comm, h, ← SetLike.mem_coe, ← hσ]
      exact ⟨x, rfl⟩
    · rintro ⟨n, hn⟩
      rw [← SetLike.mem_coe, ← hσ] at hn
      obtain ⟨x, hx⟩ := hn
      refine ⟨algebraMap S _ x * (IsLocalization.Away.invSelf T₀) ^ n, ?_⟩
      rw [map_mul, hσ', hx, map_pow]
      calc σ T₀ ^ n * y * σ' (IsLocalization.Away.invSelf T₀) ^ n
          = (σ' (IsLocalization.Away.invSelf T₀) * σ T₀) ^ n * y := by ring
        _ = y := by rw [hinv, one_pow, one_mul]
  · ext z
    rw [RingHom.mem_ker]
    constructor
    · intro hz0
      obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers T₀) z
      have hx0 : σ x = 0 := by
        have h := congrArg σ' hz
        simp only [map_mul, hσ', hz0, zero_mul] at h
        exact h.symm
      have h1 := Ideal.mem_map_of_mem (algebraMap S (Localization.Away T₀)) (hker x hx0)
      rw [Ideal.map_span, Set.image_singleton, map_mul, ← hz] at h1
      have hT : IsUnit (algebraMap S (Localization.Away T₀) T₀) :=
        IsLocalization.Away.algebraMap_isUnit T₀
      have ht : IsUnit (algebraMap S (Localization.Away T₀) t) := by
        have e : algebraMap S (Localization.Away T₀) T₀ = algebraMap S (Localization.Away T₀) t *
            algebraMap S (Localization.Away T₀) c := by rw [← map_mul, ← htT]
        rw [e] at hT
        exact isUnit_of_mul_isUnit_left hT
      have hunit : IsUnit (algebraMap S (Localization.Away T₀) t *
          algebraMap S (Localization.Away T₀) (T₀ ^ n)) :=
        ht.mul (by rw [map_pow]; exact hT.pow n)
      have hmem : z * (algebraMap S (Localization.Away T₀) t *
          algebraMap S (Localization.Away T₀) (T₀ ^ n)) ∈
          Ideal.span {algebraMap S (Localization.Away T₀) F} := by
        convert h1 using 1
        ring
      exact (Ideal.mul_unit_mem_iff_mem _ hunit).1 hmem
    · intro hz
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hz
      rw [map_mul, hσ', hF, mul_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.AwayCharts
