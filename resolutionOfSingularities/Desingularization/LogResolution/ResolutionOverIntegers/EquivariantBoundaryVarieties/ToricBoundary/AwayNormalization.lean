import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceIdealPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarSubdivisionMultiplicity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_normalization (A : Subalgebra k K) : A ≤ normalization A := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral A x from (isIntegral_algebraMap : IsIntegral A (algebraMap A K ⟨x, hx⟩)))

theorem exists_unitIn_mul_mem_adjoin_of_isLocalizationOf {A₁ R : Subalgebra k K} (hloc : IsLocalizationOf A₁ R) (X : Set K) :
    ∀ y ∈ Algebra.adjoin k ((R : Set K) ∪ X), ∃ d, (d ∈ A₁ ∧ IsUnitIn R d) ∧
      d * y ∈ Algebra.adjoin k ((A₁ : Set K) ∪ X) := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc.2 x hx
      refine ⟨b, ⟨hb, hbU⟩, ?_⟩
      rw [mul_div_cancel₀ _ hbU.2.1]
      exact Algebra.subset_adjoin (Or.inl ha)
    · exact ⟨1, ⟨A₁.one_mem, LogRegularLocus.isUnitIn_one R⟩, by rw [one_mul]; exact Algebra.subset_adjoin (Or.inr hx)⟩
  | algebraMap r =>
    exact ⟨1, ⟨A₁.one_mem, LogRegularLocus.isUnitIn_one R⟩, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, ⟨h₁, u₁⟩, hx⟩ := hx
    obtain ⟨d₂, ⟨h₂, u₂⟩, hy⟩ := hy
    refine ⟨d₁ * d₂, ⟨A₁.mul_mem h₁ h₂, LogRegularLocus.isUnitIn_mul u₁ u₂⟩, ?_⟩
    have : d₁ * d₂ * (x + y) = d₂ * (d₁ * x) + d₁ * (d₂ * y) := by ring
    rw [this]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl h₂)) hx)
      (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl h₁)) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, ⟨h₁, u₁⟩, hx⟩ := hx
    obtain ⟨d₂, ⟨h₂, u₂⟩, hy⟩ := hy
    refine ⟨d₁ * d₂, ⟨A₁.mul_mem h₁ h₂, LogRegularLocus.isUnitIn_mul u₁ u₂⟩, ?_⟩
    have : d₁ * d₂ * (x * y) = (d₁ * x) * (d₂ * y) := by ring
    rw [this]; exact Subalgebra.mul_mem _ hx hy

theorem mem_spec_normalization_adjoin_of_isLocalizationOf (hB : ChartAxioms k) {A₁ R S : Subalgebra k K} (hloc : IsLocalizationOf A₁ R) (X : Set K)
    (hS : S ∈ spec (normalization (Algebra.adjoin k ((R : Set K) ∪ X)))) :
    S ∈ spec (normalization (Algebra.adjoin k ((A₁ : Set K) ∪ X))) := by
  obtain ⟨hSl, hSlo⟩ := hB.spec_iff.1 hS
  have hDE : Algebra.adjoin k ((A₁ : Set K) ∪ X) ≤ Algebra.adjoin k ((R : Set K) ∪ X) :=
    Algebra.adjoin_mono (Set.union_subset_union_left X hloc.1)
  have hRS : R ≤ S := fun x hx => hSlo.1 (le_normalization _ (Algebra.subset_adjoin (Or.inl hx)))
  have hnum := ToricExtensionLocalChart.exists_mul_mem_normalization_of_exists_mul_mem hDE (fun d => d ∈ A₁ ∧ IsUnitIn R d) ⟨A₁.one_mem, LogRegularLocus.isUnitIn_one R⟩
    (fun a b ha hb => ⟨A₁.mul_mem ha.1 hb.1, LogRegularLocus.isUnitIn_mul ha.2 hb.2⟩)
    (fun a ha => Algebra.subset_adjoin (Or.inl ha.1)) (exists_unitIn_mul_mem_adjoin_of_isLocalizationOf hloc X)
  rw [hB.spec_iff]
  refine ⟨hSl, ⟨(ToricExtensionLocalChart.normalization_mono hDE).trans hSlo.1, fun x hx => ?_⟩⟩
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hSlo.2 x hx
  obtain ⟨d₁, ⟨h₁A, h₁U⟩, h₁⟩ := hnum a ha
  obtain ⟨d₂, ⟨h₂A, h₂U⟩, h₂⟩ := hnum b hb
  have hd₁ := le_normalization _ (Algebra.subset_adjoin (Or.inl h₁A) :
    d₁ ∈ Algebra.adjoin k ((A₁ : Set K) ∪ X))
  have hd₂ := le_normalization _ (Algebra.subset_adjoin (Or.inl h₂A) :
    d₂ ∈ Algebra.adjoin k ((A₁ : Set K) ∪ X))
  refine ⟨d₁ * a * d₂, Subalgebra.mul_mem _ h₁ hd₂, d₂ * b * d₁, Subalgebra.mul_mem _ h₂ hd₁,
    LogRegularLocus.isUnitIn_mul (LogRegularLocus.isUnitIn_mul ⟨hRS h₂U.1, h₂U.2.1, hRS h₂U.2.2⟩ hbU) ⟨hRS h₁U.1, h₁U.2.1, hRS h₁U.2.2⟩, ?_⟩
  have := h₁U.2.1; have := h₂U.2.1; have := hbU.2.1
  field_simp

theorem adjoin_unitMonomial_le_away (hB : ChartAxioms k) {A₁ : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    {α : Fin r → ℤ} (hmem : ∀ a ∈ Q, unitMonomial e a ∈ A₁) (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hint : IsInterior Q α) (M : Set (Fin r → ℤ)) :
    Algebra.adjoin k ((A₁ : Set K) ∪ {f | ∃ a ∈ M, f = unitMonomial e a}) ≤ away A₁ (unitMonomial e α) := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨m, -, rfl⟩)
  · exact AwayLocalization.le_away A₁ _ hx
  · obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := exists_eq_sub_of_closure_eq_top hgen m
    obtain ⟨N, hN⟩ := hint.2 q₂ hq₂
    refine (hB.mem_away (hmem α hint.1) (unitMonomial_ne_zero e α)).2 ⟨N, ?_⟩
    have : unitMonomial e α ^ N * unitMonomial e (q₁ - q₂) = unitMonomial e (q₁ + (N • α - q₂)) := by
      rw [unitMonomial_add, unitMonomial_sub, unitMonomial_sub, unitMonomial_nsmul]
      have := unitMonomial_ne_zero e q₂; have := unitMonomial_ne_zero e α
      field_simp
    rw [this]; exact hmem _ (Q.add_mem hq₁ hN)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
