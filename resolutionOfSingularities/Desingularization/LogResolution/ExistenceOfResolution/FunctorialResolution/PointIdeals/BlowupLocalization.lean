import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.ChartLocalizationCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.DenominatorRelations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.BlowupLocalization
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {R : Type u} [CommRing R] [IsDomain R] (q : Ideal R) [q.IsPrime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.localization_algebraMap_injective : Function.Injective (algebraMap R (Localization.AtPrime q)) :=
  IsLocalization.injective (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.exists_localization_fraction (x : Localization.AtPrime q) : ∃ a b : R, b ∉ q ∧
    x * algebraMap R _ b = algebraMap R _ a ∧ (IsUnit x → a ∉ q) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
  refine ⟨a, b, b.2, IsLocalization.mk'_spec _ _ _, fun hu => ?_⟩
  have h1 : IsUnit (algebraMap R (Localization.AtPrime q) a) := by
    rw [← IsLocalization.mk'_spec (Localization.AtPrime q) a b]
    exact hu.mul ((IsLocalization.map_units (Localization.AtPrime q) b))
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q) q a).1 h1

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.blowupLocal_of_normalizedChart (p : ℕ) [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.NormalizedBlowupChartLocalization.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.BlowupChartDenominatorRelations.{u} p := by
  intro sB Bs s X ρ hO D Q hQ hFQ g
  set I := Ideal.span {D.chart.C.equation p} with hI
  haveI : IsDomain (D.chart.S ⧸ I) := D.chart_isStrict.2.1
  have hIQ : I ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 hFQ
  set q : Ideal (D.chart.S ⧸ I) := Q.map (Ideal.Quotient.mk I) with hq
  haveI : q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
    rw [Ideal.mk_ker]; exact hIQ)
  have hmemq : ∀ s, Ideal.Quotient.mk I s ∈ q ↔ s ∈ Q := fun s => Ideal.mem_quotient_iff_mem hIQ
  obtain ⟨N, _, ψ, φ, c, h1, h2, h3, h4⟩ := hN sB Bs s X ρ hO D q
  set L := Localization.AtPrime q
  set μ : D.chart.S →+* L := (algebraMap (D.chart.S ⧸ I) L).comp (Ideal.Quotient.mk I) with hμ
  have hμ0 : ∀ s, μ s = 0 → s ∈ I := by
    intro s hs
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.localization_algebraMap_injective q
    rw [map_zero]; exact hs
  have hφψ : ∀ x, φ (ψ x) = μ (D.baseLift.L.Φ x) := h1
  obtain ⟨n₁, n₂, hu, hg⟩ := h4 g
  obtain ⟨k₁, hh₁, e₁⟩ := h2 n₁
  obtain ⟨k₂, ee₂, e₂⟩ := h2 n₂
  obtain ⟨k₃, y₀, e₃⟩ := h3
  obtain ⟨a, b, hb, hab, hau⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.exists_localization_fraction q (φ n₂)
  obtain ⟨a', b', hb', hab', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.exists_localization_fraction q (φ y₀)
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a'
  obtain ⟨d', rfl⟩ := Ideal.Quotient.mk_surjective b'
  have hau' := hau hu
  refine ⟨c, ee₂ * c ^ k₁, hh₁ * c ^ k₂, k₁ + k₂, k₃, w, d, d', y, fun h => hau' ((hmemq w).2 h),
    fun h => hb ((hmemq d).2 h), fun h => hb' ((hmemq d').2 h), ?_, ?_, ?_⟩
  · apply hμ0
    have E1 := congrArg φ e₁
    have E2 := congrArg φ e₂
    simp only [map_mul, map_pow, hφψ] at E1 E2
    simp only [map_sub, map_mul, map_pow]
    change μ g * (μ (D.baseLift.L.Φ ee₂) * μ (D.baseLift.L.Φ c) ^ k₁) - μ (D.baseLift.L.Φ hh₁) * μ (D.baseLift.L.Φ c) ^ k₂ = 0
    have hg' : μ g * φ n₂ = φ n₁ := hg
    rw [← E1, ← E2, ← hg']
    ring
  · apply hμ0
    have E2 := congrArg φ e₂
    simp only [map_mul, map_pow, hφψ] at E2
    simp only [map_sub, map_mul, map_pow]
    have hab1 : φ n₂ * μ d = μ w := hab
    rw [← E2, ← hab1]
    ring
  · apply hμ0
    have E3 := congrArg φ e₃
    simp only [map_mul, map_pow, hφψ] at E3
    simp only [map_sub, map_mul, map_pow]
    have hab2 : φ y₀ * μ d' = μ y := hab'
    rw [E3, ← hab2]
    ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.BlowupLocalization
