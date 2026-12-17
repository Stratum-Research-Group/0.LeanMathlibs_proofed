import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialFacePrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BoundaryComponents
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

def DVRPointIsLogRegular (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K]
  (π : IdealSheaf k K) (ξ : Subalgebra k K) (g : K), IsChartPoint ξ → g ∈ ξ → g ≠ 0 → ¬ IsUnitIn ξ g →
  (∀ y : K, y ≠ 0 → ∃ n : ℤ, IsUnitIn ξ (y / g ^ n)) → radicalIn ξ (π ξ) = radicalIn ξ {g} → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular π ξ

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {p : ℕ}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem exists_nonneg_isUnitIn_div_zpow_of_mem (hM : ChartMonomialExpansionProperties k) (hp : p.Prime) (hnu : ¬ IsUnit (p : k))
    (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {ξ : Subalgebra k K} (hξA : ξ ∈ spec A) (hαξ : unitMonomial e α ∈ nonUnitsIn ξ)
    {φ : (Fin r → ℤ) →+ ℤ} (hφ0 : ∀ q ∈ Q, 0 ≤ φ q) {g : K} (hgξ : g ∈ ξ)
    (hU4 : ∀ b, IsUnitIn ξ (unitMonomial e b / g ^ (φ b)))
    (hmax : ∀ h ∈ ξ, ¬ IsUnitIn ξ h → h ∈ nonunitMonomialIdeal ξ e Q) {x : K} (hx : x ∈ ξ) (hx0 : x ≠ 0) :
    ∃ n : ℤ, 0 ≤ n ∧ IsUnitIn ξ (x / g ^ n) := by
  classical
  obtain ⟨s, h, hE, hxs⟩ := (hM K A p Q e α β hp hnu T ξ hξA hαξ).1 x hx hx0
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hxs
    exact hx0 hxs
  obtain ⟨q₀, hq₀s, hmin⟩ := s.exists_min_image φ hne
  have hsing : ∀ q ∈ s, q = q₀ := by
    intro q hq
    refine (hE.2.1 q₀ hq₀s q hq ?_).symm
    have hd : 0 ≤ φ (q - q₀) := by
      rw [map_sub]
      have := hmin q hq
      omega
    have : unitMonomial e q / unitMonomial e q₀ = unitMonomial e (q - q₀) / g ^ (φ (q - q₀)) * g ^ (φ (q - q₀)) := by
      rw [unitMonomial_sub]
      by_cases hg0 : g = 0
      · have := (hU4 (q - q₀)).2.1
        rw [hg0] at this
        rcases eq_or_ne (φ (q - q₀)) 0 with h0 | h0
        · simp [h0]
        · exact absurd (by rw [zero_zpow _ h0, div_zero]) this
      · rw [div_mul_cancel₀ _ (zpow_ne_zero _ hg0)]
    rw [this]
    have hgp : g ^ (φ (q - q₀)) ∈ ξ := by
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hd
      rw [hm, zpow_natCast]
      exact ξ.pow_mem hgξ m
    exact ξ.mul_mem (hU4 (q - q₀)).1 hgp
  have hs : s = {q₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hq₀s, hsing⟩
  rw [hs, Finset.sum_singleton] at hxs
  have hhu : IsUnitIn ξ (h q₀) := by
    by_contra hn
    exact (hE.2.2 q₀ hq₀s).2 (hmax _ (hE.2.2 q₀ hq₀s).1 hn)
  refine ⟨φ q₀, hφ0 q₀ (hE.1 hq₀s), ?_⟩
  rw [hxs, mul_comm, mul_div_assoc]
  exact LocalToricChart.isUnitIn_mul hhu (hU4 q₀)

theorem exists_isUnitIn_div_zpow_of_ne_zero {ξ : Subalgebra k K} (hfrac : ∀ y : K, ∃ a ∈ ξ, ∃ b ∈ ξ, b ≠ 0 ∧ y = a / b) {g : K}
    (hg0 : g ≠ 0) (hpos : ∀ x ∈ ξ, x ≠ 0 → ∃ n : ℤ, 0 ≤ n ∧ IsUnitIn ξ (x / g ^ n)) {y : K} (hy : y ≠ 0) :
    ∃ n : ℤ, IsUnitIn ξ (y / g ^ n) := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac y
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hy (zero_div b)
  obtain ⟨n₁, -, h₁⟩ := hpos a ha ha0
  obtain ⟨n₂, -, h₂⟩ := hpos b hb hb0
  refine ⟨n₁ - n₂, ?_⟩
  have := LocalToricChart.isUnitIn_div h₁ h₂
  rwa [show a / g ^ n₁ / (b / g ^ n₂) = a / b / g ^ (n₁ - n₂) by
    rw [zpow_sub₀ hg0]; field_simp] at this

theorem isChartPoint_and_exists_eq_div_of_isNormalVariety {V : PointSpace k K} (hV : IsNormalVariety V) {ξ : Subalgebra k K} (hξ : ξ ∈ V) :
    IsChartPoint ξ ∧ ∀ y : K, ∃ a ∈ ξ, ∃ b ∈ ξ, b ≠ 0 ∧ y = a / b := by
  obtain ⟨s, -, -, hs, hVeq⟩ := hV.1
  rw [hVeq] at hξ
  simp only [Set.mem_iUnion] at hξ
  obtain ⟨A', hA's, hξA'⟩ := hξ
  refine ⟨⟨A', hs A' hA's, hξA'⟩, fun y => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hs A' hA's).2.1 y
  exact ⟨a, le_of_mem_spec hξA' ha, b, le_of_mem_spec hξA' hb, hb0, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents
