import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.AwayCharts
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.TwistOfGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.ToroidalChartAway
open scoped BigOperators
section
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.exists_toroidalChart_away_mul [IsDomain k] [IsNoetherianRing k] [CharZero k] [FaithfulSMul k K] {p : ℕ} {A : Subalgebra k K} {s : K} (hs : s ∈ A) (hs0 : s ≠ 0) {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A s) Q e α) {f : K}
    (hf : f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A s) (hf0 : f ≠ 0) :
    ∃ m : ℕ, s ^ m * f ∈ A ∧ Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A (s * (s ^ m * f))) Q e α) := by
  have hfσ : f ∈ Set.range T.σ := by rw [T.range]; exact hf
  obtain ⟨T₀, hT₀⟩ := hfσ
  have hF : T.σ ((p : T.S) - T.G) = 0 := by
    have : (p : T.S) - T.G ∈ RingHom.ker T.σ := by rw [T.ker]; exact Ideal.subset_span rfl
    exact this
  have hker : ∀ x, T.σ x = 0 → 1 * x ∈ Ideal.span {(p : T.S) - T.G} := by
    intro x hx
    rw [one_mul, ← T.ker]
    exact hx
  obtain ⟨σ', hσ', ⟨m, hm, hrange'⟩, hker'⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_localization_away_chart T.σ hs hs0 T.range T₀ (by rw [hT₀]; exact hf0) ((p : T.S) - T.G) 1 T₀
      (one_mul _).symm hF hker
  rw [hT₀] at hm hrange'
  refine ⟨m, hm, ⟨?_⟩⟩
  exact
    { toric := T.toric
      αint := T.αint
      c := T.c
      y := T.y
      S := Localization.Away T₀
      σ := σ'
      G := algebraMap T.S (Localization.Away T₀) T.G
      range := hrange'
      σconst := fun a => by
        rw [IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q T.c) T.S (Localization.Away T₀), hσ', T.σconst]
      σmono := fun q => by
        rw [IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q T.c) T.S (Localization.Away T₀), hσ', T.σmono]
      σy := fun i => by
        rw [IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q T.c) T.S (Localization.Away T₀), hσ', T.σy]
      ker := by rw [hker', map_sub, map_natCast]
      Gint := by
        have := Ideal.mem_map_of_mem (algebraMap T.S (Localization.Away T₀)) T.Gint
        rw [Ideal.map_span] at this
        refine Ideal.span_mono ?_ this
        rintro _ ⟨x, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨q, hq, (IsScalarTower.algebraMap_apply _ _ _ _).symm⟩ }

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.ToroidalChartAway
