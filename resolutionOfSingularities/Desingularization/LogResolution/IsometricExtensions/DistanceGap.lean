import Desingularization.LogResolution.IsometricExtensions.MatrixDistanceIsometry
open scoped NNReal Topology
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MatrixDistance

universe u
namespace Desingularization.LogResolution.FiberSystems

lemma distanceGap_constant_bounds {c C₀ t₀ : ℝ} (hc : 1 < c) (hC₀ : 0 < C₀) (ht₀ : 0 < t₀) (N : ℝ) (hN0 : 0 ≤ N) :
    let c₂ := min (Real.sqrt c) ((1 + Real.exp t₀) / 2)
    let δ := Real.log c₂ / (2 * C₀ * (N + 1))
    1 < c₂ ∧ c₂ < Real.exp t₀ ∧ c₂ * c₂ ≤ c ∧ c₂ ≤ c ∧ 0 < δ ∧ C₀ * (N * δ) < Real.log c₂ := by
  intro c₂ δ
  have hE1 : 1 < Real.exp t₀ := by simpa using Real.exp_lt_exp.mpr ht₀
  have hs : 1 < Real.sqrt c := by rw [Real.lt_sqrt zero_le_one]; simpa using hc
  have hc₂1 : 1 < c₂ := lt_min hs (by linarith)
  have hc₂t : c₂ < Real.exp t₀ := (min_le_right _ _).trans_lt (by linarith)
  have hc₂sq : c₂ * c₂ ≤ c := by
    have h1 : c₂ ≤ Real.sqrt c := min_le_left _ _
    calc c₂ * c₂ ≤ Real.sqrt c * Real.sqrt c := mul_self_le_mul_self (by linarith) h1
      _ = c := Real.mul_self_sqrt (by linarith)
  have hlog : 0 < Real.log c₂ := Real.log_pos hc₂1
  have hδ0 : 0 < δ := by positivity
  refine ⟨hc₂1, hc₂t, hc₂sq, by nlinarith, hδ0, ?_⟩
  have e : C₀ * (N * δ) = N * Real.log c₂ / (2 * (N + 1)) := by
    simp only [δ]; field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith

lemma norm_embedding_algebraMap {p j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (c : P) :
    ‖G.ψ (algebraMap P G.O c)‖ = ‖c‖ := by
  rw [G.iso]
  have : ((algebraMap P G.O c : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C c := rfl
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

end Desingularization.LogResolution.FiberSystems
