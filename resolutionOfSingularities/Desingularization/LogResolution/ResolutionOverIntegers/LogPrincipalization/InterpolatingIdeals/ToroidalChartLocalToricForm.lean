import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ToricChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwayNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a - b) = unitMonomial e a / unitMonomial e b := by
  unfold unitMonomial
  rw [← Units.val_div_eq_div_val, ← Finset.prod_div_distrib]
  congr 2
  ext i
  simp [zpow_sub, div_eq_mul_inv]

theorem unitMonomial_mem_boundaryMonoid {π₁ : IdealSheaf k K} {R₁ : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α : Fin r → ℤ} (hmem : ∀ q ∈ Q, unitMonomial e q ∈ R₁) (hα : IsInterior Q α)
    (hπ : π₁ R₁ = spanIn R₁ {unitMonomial e α}) {q : Fin r → ℤ} (hq : q ∈ Q) : unitMonomial e q ∈ boundaryMonoid π₁ R₁ := by
  refine ⟨hmem q hq, Units.ne_zero _, fun x hx => ?_⟩
  rw [hπ] at hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨N, hN⟩ := hα.2 q hq
  refine ⟨R₁.mul_mem c.2 (hmem α hα.1), N, ?_⟩
  have h1 : ((c • unitMonomial e α : K)) ^ N = ((c : K) ^ N * unitMonomial e (N • α - q)) * unitMonomial e q := by
    rw [Submonoid.smul_def, smul_eq_mul, mul_pow, mul_assoc, ← unitMonomial_nsmul]
    congr 1
    rw [unitMonomial_sub]
    have : unitMonomial e q ≠ 0 := Units.ne_zero _
    field_simp
  rw [h1]
  exact Submodule.smul_mem _ (⟨_, R₁.mul_mem (R₁.pow_mem c.2 N) (hmem _ hN)⟩ : R₁)
    (Submodule.subset_span rfl)

theorem unitMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : unitMonomial e (Pi.single i 1) = (e i : K) := by
  unfold unitMonomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem exists_isUnitIn_mul_laurentMonomial_of_unit {π₁ : IdealSheaf k K} {B₀ R₁ : Subalgebra k K} {G : Set K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    {e : Fin r → Kˣ} {α : Fin r → ℤ} (hmem : ∀ q ∈ Q, unitMonomial e q ∈ R₁) (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hα : IsInterior Q α) (hπ : π₁ R₁ = spanIn R₁ {unitMonomial e α}) (hM1 : IsLocalToricForm B₀ G π₁ R₁) :
    ∀ g ∈ Set.range (fun i => (e i : K)), ∃ u χ, IsUnitIn R₁ u ∧ χ ∈ laurentMonomials G ∧ g = u * χ := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨q₁, hq₁, q₂, hq₂, hq⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.exists_eq_sub_of_closure_eq_top hgen (Pi.single i 1)
  obtain ⟨u₁, χ₁, hu₁, hχ₁, h₁⟩ := hM1.2 _ (unitMonomial_mem_boundaryMonoid hmem hα hπ hq₁)
  obtain ⟨u₂, χ₂, hu₂, hχ₂, h₂⟩ := hM1.2 _ (unitMonomial_mem_boundaryMonoid hmem hα hπ hq₂)
  have he₂ : unitMonomial e q₂ ≠ 0 := Units.ne_zero _
  have hχ₂0 : χ₂ ≠ 0 := fun h => he₂ (by rw [h₂, h, mul_zero])
  refine ⟨u₁ / u₂, χ₁ / χ₂, isUnitIn_div hu₁ hu₂, div_mem_laurentMonomials hχ₁ hχ₂ hχ₂0, ?_⟩
  show (e i : K) = _
  rw [← unitMonomial_single, hq, unitMonomial_sub, h₁, h₂]
  have := hu₂.2.1
  field_simp

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
