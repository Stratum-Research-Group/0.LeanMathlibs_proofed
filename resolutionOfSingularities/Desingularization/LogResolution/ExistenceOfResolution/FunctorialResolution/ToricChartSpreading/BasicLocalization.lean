import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.ToroidalChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.BasicLocalization

section
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_common_basic_localization {A B R : Subalgebra k K} (hA : A.FG) (hB : B.FG) (hRA : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A)
    (hRB : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec B) : ∃ f ∈ A, ∃ g ∈ B, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R f ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R g ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A f = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B g := by
  obtain ⟨f1, hf1, hu1, hB1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_isUnitIn_le_away_of_fg hRA hB (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_of_mem_spec hRB)
  obtain ⟨g1, hg1, hv1, hA1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_isUnitIn_le_away_of_fg hRB hA (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_of_mem_spec hRA)
  have hf0 := hu1.2.1
  have hg0 := hv1.2.1
  obtain ⟨m, hm⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hg1 hg0).1 (hA1 hf1)
  obtain ⟨g, hgd⟩ : ∃ g, g = g1 * (g1 ^ m * f1) := ⟨_, rfl⟩
  have hg : g ∈ B := hgd ▸ mul_mem hg1 hm
  obtain ⟨n, hn⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hf1 hf0).1 (hB1 hg)
  obtain ⟨f, hfd⟩ : ∃ f, f = f1 * (f1 ^ n * g) := ⟨_, rfl⟩
  have hf : f ∈ A := hfd ▸ mul_mem hf1 hn
  have hgU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R g := hgd ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul hv1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_pow hv1 m) hu1)
  have hfU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R f := hfd ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul hu1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_pow hu1 n) hgU)
  have hg0' := hgU.2.1
  refine ⟨f, hf, g, hg, hfU, hgU, le_antisymm ?_ ?_⟩
  · have hf1i : f1⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B g := by
      have : f1⁻¹ = g1 ^ (m + 1) * g⁻¹ := by rw [hgd]; field_simp; ring
      rw [this]; exact mul_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B g (pow_mem hg1 _)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away B g)
    have hg1i : g1⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B g := by
      have : g1⁻¹ = (g1 ^ m * f1) * g⁻¹ := by rw [hgd]; field_simp
      rw [this]; exact mul_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B g hm) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away B g)
    have hAg : A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B g := hA1.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.away_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B g) hg1i)
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.away_le hAg
    have : f⁻¹ = f1⁻¹ ^ (n + 1) * g⁻¹ := by rw [hfd, mul_inv, mul_inv, ← inv_pow]; ring
    rw [this]; exact mul_mem (pow_mem hf1i _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away B g)
  · have hf1i : f1⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A f := by
      have : f1⁻¹ = (f1 ^ n * g) * f⁻¹ := by rw [hfd]; field_simp
      rw [this]; exact mul_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A f hn) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away A f)
    have hBf : B ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A f := hB1.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.away_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A f) hf1i)
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.away_le hBf
    have : g⁻¹ = f1 ^ (n + 1) * f⁻¹ := by rw [hfd]; field_simp; ring
    rw [this]; exact mul_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A f (pow_mem hf1 _)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away A f)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.localizationAway_one (A : Subalgebra k K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A 1 = A :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.away_le le_rfl (by rw [inv_one]; exact one_mem A)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away A 1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.nonempty_toric_chart_away [IsDomain k] [IsNoetherianRing k] [CharZero k] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) {s : K}
    (hs : s ∈ A) (hs0 : s ≠ 0) : Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A s) Q e α) := by
  have T1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A 1) Q e α := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.localizationAway_one A).symm ▸ T
  obtain ⟨m, -, hT⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.exists_toroidalChart_away_mul (one_mem A) one_ne_zero T1
    (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.localizationAway_one]; exact hs) hs0
  simpa only [one_pow, one_mul] using hT

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.BasicLocalization
