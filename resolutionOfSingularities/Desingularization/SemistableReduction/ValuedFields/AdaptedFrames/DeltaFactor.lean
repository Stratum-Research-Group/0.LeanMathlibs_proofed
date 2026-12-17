import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.VariableChangeExtension
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}

theorem moves_of_factor (U : UnitData k p η j) {M B₀ : IntermediateField k K} {m : ℕ} (H : NormalHull η M B₀ m)
    (δ : U.AA ≃+* U.AA) (z : Fin m → P) (g : P ≃+* P) (hg : ∀ x : P, x ≠ 0 → ‖g x - x‖ < ‖x‖)
    (hgη : ∀ h : M, g (η h) = evalAt z (H.ex h)) (hgK : ∀ c : U.AA, (c : P) ∈ U.K' → g (δ c) = c)
    (hiso : ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖) (hfix : ∀ x, δ ⟨η x, U.hL x⟩ = ⟨η x, U.hL x⟩) :
    MovedSet U H δ 0 z := by
  intro r c h hc hle
  set y : U.AA := ∑ s, c s * ⟨η (h s), U.hL _⟩ with hydef
  have hy' : (y : P) = ∑ s, (c s : P) * η (h s) := by rw [hydef]; push_cast; rfl
  have hy : ((δ y : U.AA) : P) = ∑ s, (δ (c s) : P) * η (h s) := by
    rw [hydef, map_sum]; push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, hfix]; push_cast; rfl
  have h0 : ∀ s, evalAt (0 : Fin m → P) (H.ex (h s)) = η (h s) := fun s => by
    rw [eval_at_zero, H.const]
  have hgy : g (δ y : P) = ∑ s, (c s : P) * evalAt z (H.ex (h s)) := by
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, hgK _ (hc s), hgη]
  simp_rw [h0]
  rw [← hgy, ← hy]
  by_cases hy0 : ((δ y : U.AA) : P) = 0
  · rw [hy0, map_zero, sub_zero, norm_zero]; exact zero_lt_one
  · calc _ < ‖((δ y : U.AA) : P)‖ := hg _ hy0
      _ = ‖(y : P)‖ := hiso y
      _ ≤ 1 := by rw [hy']; exact hle

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n}

theorem factor_eq_delta (Y : ChartDatum p η t j hj .top) (U : UnitData k p η j) (hK : U.K' = Y.T.K')
    (hKj : Y.Kj = Y.T.K')
    (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    (δ : U.AA ≃+* U.AA) (δ₁ : Fin j → series j P) (hC : Correspondence Y U δ δ₁)
    (hbase : ∀ c : U.AA, (c : P) ∈ U.K' → (δ c : P) ∈ U.K') (b : Fin n → P)
    (hb : ∀ m, b (Fin.castLE hj m) = constantCoeff (δ₁ m)) (c : U.AA) (hc : (c : P) ∈ U.K')
    (x : Y.KKj) (hx : (x : P) = c) : evalAt b (Y.tayj x) = δ c := by
  have hxK : (x : P) ∈ Y.Kj := by rw [hKj, hx, ← hK]; exact hc
  have hmem : ((δ c : U.AA) : P) ∈ Y.KKj := Y.Kj_le (by rw [hKj, ← hK]; exact hbase c hc)
  have e1 := hC c x ⟨_, hmem⟩ hc hx rfl
  rw [eval_base hj b (hOnly x hxK)]
  have : (fun m => b (Fin.castLE hj m)) = fun m => constantCoeff (δ₁ m) := funext hb
  rw [this, ← constantCoeff_comp, e1, constantCoeff_varChange, Y.tayj_c]

theorem factor_eta (Y : ChartDatum p η t j hj .top)
    (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj) (g : P ≃+* P) (b : Fin n → P)
    (hgx : ∀ x : Y.KKj, g x = evalAt b (Y.tayj x)) (h : Y.S.M) :
    g (η h) = evalAt b (Y.S.Φ h) := by
  have e := hgx ⟨_, hT2 h⟩
  rw [hT1 h ⟨_, hT2 h⟩ rfl] at e
  exact e

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
